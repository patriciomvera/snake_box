import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s29619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (node (lf 11745468579) (lf 9150593972437638709312) (lf 11745468579) (lf 11745468579)) (node (lf 876635) (lf 8117288045344570212364) (lf 876635) (lf 876635)) (node (lf 16174948529) (lf 1071965573703647264) (lf 16174948529) (lf 16174948529))) (node (node (lf 95667176464518) (lf 1008911879311720512) (lf 95667176464518) (lf 95667176464518)) (node (lf 131404458745999) (lf 108863664799758) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869851) (lf 6936669404126758780942) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 9445723854422925869104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971199107220) (lf 8412553050711841521688) (lf 87971199107220) (lf 87971199107220)) (node (lf 9076653869361316282518) (lf 999887086193197088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490593) (lf 936833394820726804) (lf 141302345490593) (lf 141302345490593)) (lf 116061638510497148659695680)) (node (node (lf 8191210140627843072142) (lf 9150449844055423057960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 135805659562094) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 891802896507895834) (lf 15906726115) (lf 15906726115)) (lf 3260721))) (node (node (node (lf 89070240841860) (lf 3277185) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538393350157) (lf 9150666042126304673878) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 936845488911941644) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 6936768495413189017636) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252850316) (lf 6198817661073102192664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751733905) (lf 806232304161914900) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441861204) (lf 9445453619753585475598) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527037) (lf 8191345264005464424508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214813709) (lf 9298122867041077215256) (lf 2214813709) (lf 2214813709)) (node (lf 16711688377) (lf 990882084149420068) (lf 16711688377) (lf 16711688377)) (node (lf 1053968771944571042) (lf 891802896105242644) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079184) (lf 9150666016837537234984) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 1112519964609069148) (lf 1581121) (lf 1581121)) (node (lf 132507057823917) (lf 8191201130125690634266) (lf 132507057823917) (lf 132507057823917)) (lf 3277117))) (node (node (node (lf 188423) (lf 1144052852273938499) (lf 188423) (lf 188423)) (node (lf 15906218125) (lf 1112473779751305228) (lf 15906218125) (lf 15906218125)) (node (lf 6376054867) (lf 1062958373106712588) (lf 6376054867) (lf 6376054867)) (node (lf 16443547829) (lf 1062958374717325348) (lf 16443547829) (lf 16443547829))) (node (node (lf 5704687637) (lf 7895963151853741735960) (lf 5704687637) (lf 5704687637)) (node (lf 33538661720085) (lf 1112477079225761818) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025195735) (lf 891816089842319374) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887647) (lf 1062970471626932316) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6241296397) (lf 8264952079822667284510) (lf 6241296397) (lf 6241296397)) (node (lf 35738222026805) (lf 1112511165563125808) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 8117414150532183326740) (lf 16443547813) (lf 16443547813)) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 8855446056262632734764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171361) (lf 936826797213990924) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361574202983892762670) (lf 9445723842328297963546) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3277149))) (node (node (node (lf 1206988890263601156) (lf 1144001176435408926) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585039) (lf 999897532962947084) (lf 61027123585039) (lf 61027123585039)) (node (lf 991319) (lf 9445795892225754628108) (lf 991319) (lf 991319)) (node (lf 8389615675) (lf 8781496952580097933360) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 6862972505321892069400) (lf 14429642899) (lf 14429642899)) (node (lf 466983) (lf 1112479278651703328) (lf 466983) (lf 466983)) (node (lf 6510338141) (lf 1071971070053826574) (lf 6510338141) (lf 6510338141)) (node (lf 70927023808609) (lf 1071986467645800556) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122606352326811) (lf 6641611585233067819048) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187757) (lf 1112511166368432188) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711999657) (lf 8781641052375011262484) (lf 16711999657) (lf 16711999657)) (lf 3211553)) (node (node (lf 11745419427) (lf 8855301945472603127860) (lf 11745419427) (lf 11745419427)) (node (lf 15369674885) (lf 9445399575458545303564) (lf 15369674885) (lf 15369674885)) (node (lf 1657395039200722992) (lf 8117360113933724549152) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3195245)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 15772115117) (lf 9298239982621621616704) (lf 15772115117) (lf 15772115117)) (node (lf 7449862223) (lf 9445453618654073847820) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1062963872007028768) (lf 2023669) (lf 2023669))) (node (node (lf 97316511015053) (lf 1135012668878323776) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695688745) (lf 135803645837326) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846135515) (lf 8707556835206096961550) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 9445795912016963928112) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 101165808427156) (lf 8265006119719660945432) (lf 101165808427156) (lf 101165808427156)) (node (lf 3825639449) (lf 1112519960582537248) (lf 3825639449) (lf 3825639449)) (node (lf 141302345375905) (lf 6051252713483388846100) (lf 141302345375905) (lf 141302345375905)) (lf 141304358904033)) (node (node (lf 88521357598865) (lf 8265096200508301541416) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228243487) (lf 120960238674012) (lf 4228243487) (lf 4228243487)) (node (lf 16846282987) (lf 8781388854094412939290) (lf 16846282987) (lf 16846282987)) (lf 3391797))) (node (node (node (lf 303109) (lf 810740295393411083) (lf 303109) (lf 303109)) (node (lf 59927477723173) (lf 9372026976508780085344) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380739747986) (lf 8781442889593360089100) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131061) (lf 8707655926492527198244) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 8264852997332330070040) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320616) (lf 1112485874916261908) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1135030266232520916) (lf 8117306060842591354894) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131196) (lf 8707863105269526151228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4093861909) (lf 9371954879332323426328) (lf 4093861909) (lf 4093861909)) (node (lf 1531963) (lf 1062947929356861476) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8707601874500905631764) (lf 15906676963) (lf 15906676963)) (lf 3547567)) (node (node (lf 6644080675) (lf 9372062974519473537064) (lf 6644080675) (lf 6644080675)) (node (lf 70922862567457) (lf 1071978769118249054) (lf 70922862567457) (lf 70922862567457)) (node (lf 1080994218402152620) (lf 114362498105370) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 864774701003046936) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 1112479277309526028) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976533143) (lf 999913475881549836) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 1062963872275464228) (lf 974951) (lf 974951))) (node (node (lf 99516071190661) (lf 8855193843688383250456) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568007182266614972436) (lf 1112485875318915098) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123710025162911) (lf 8707709957593427836942) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 1071978770393317470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10478164998019837231116) (lf 8412553054010376405022) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 68723570860085) (lf 1112519961656279088) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911075) (lf 9445579723841686962196) (lf 16040911075) (lf 16040911075)) (lf 3293455)) (node (node (lf 125905692598437) (lf 9298276000423524368428) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 8781289767206029213708) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735727) (lf 6493992592248802672672) (lf 140203907735727) (lf 140203907735727)) (lf 3211615))) (node (node (node (lf 11543904397) (lf 1008898685172187176) (lf 11543904397) (lf 11543904397)) (node (lf 11879702695) (lf 1112519959240359948) (lf 11879702695) (lf 11879702695)) (node (lf 8120967253) (lf 6051198666989325418510) (lf 8120967253) (lf 8120967253)) (node (lf 16980599003) (lf 999907980739330096) (lf 16980599003) (lf 16980599003))) (node (node (lf 7895918115861830975622) (lf 9297942723055982067736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 846775146974248992) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 8781641049076476379150) (lf 6510338081) (lf 6510338081)) (node (lf 70927023611969) (lf 8781713149551467921500) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606352326799) (lf 8264952085320225423400) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021037) (lf 1112519962461585468) (lf 139100906021037) (lf 139100906021037)) (node (lf 16712081577) (lf 6051252716781923729434) (lf 16712081577) (lf 16712081577)) (lf 3195173)) (node (node (lf 1384489) (lf 9298167918430513791028) (lf 1384489) (lf 1384489)) (node (lf 15302557828) (lf 6936669403027247153164) (lf 15302557828) (lf 15302557828)) (node (lf 17248952559) (lf 9445525687243228184608) (lf 17248952559) (lf 17248952559)) (lf 3342701)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 128654538801314) (lf 9372081002112122585152) (lf 128654538801314) (lf 128654538801314)) (node (lf 16107962577) (lf 936838891842076684) (lf 16107962577) (lf 16107962577)) (node (lf 2007219) (lf 8707854082677108604960) (lf 2007219) (lf 2007219))) (node (node (lf 114910844559503) (lf 1135030261064368224) (lf 114910844559503) (lf 114910844559503)) (node (lf 11216124835161333661736) (lf 1062947927880466446) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967070875) (lf 6493974567954688507918) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 1062958376327938108) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85232590957989897410068490) (lf 8265096191712208519192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 1112485875990003748) (lf 8120705081) (lf 8120705081)) (node (lf 9445746397716005126304) (lf 936836693355659284) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304224751809)) (node (node (lf 123708011454623) (lf 9150548923247225389096) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 129756332187756) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 8117360110635189665818) (lf 1941613) (lf 1941613)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 1134999473395925003) (lf 10000375941) (lf 10000375941)) (node (lf 12685025453) (lf 9298276037806919712880) (lf 12685025453) (lf 12685025453)) (node (lf 121510330785941) (lf 8117414146134136815628) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 936852087592419364) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 9150296712871999160344) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 114361222987796) (lf 483379) (lf 483379)) (node (lf 138553499295956) (lf 9445471634152094990350) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872510601273245884) (lf 9445795918614033694780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6241624091) (lf 9298275989428408090648) (lf 6241624091) (lf 6241624091)) (node (lf 105016045559963) (lf 846775148047990832) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789605) (lf 936845489448812564) (lf 15369789605) (lf 15369789605)) (lf 3227913)) (node (node (lf 1368227) (lf 9297969755648862617644) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241696) (lf 1153052358504087662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 1071965573300994074) (lf 1957999) (lf 1957999)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 1080947483117223960) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 108863664783372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553853078) (lf 8191345237617185357836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 8781641061171104284708) (lf 2023639) (lf 2023639))) (node (node (lf 7822230218758660702340) (lf 6641602569237720039448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 114361223036954) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612319) (lf 990900779202871310) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 1153052359779156078) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165839) (lf 8412724190796216795166) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311925) (lf 135802975125564) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 1062958373643583508) (lf 15503777959) (lf 15503777959)) (lf 3277077)) (node (node (lf 8412490009117514285188) (lf 8264979110216524578862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 6051198665889813790732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144046262788374702) (lf 8117306070738196004896) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3514795))) (node (node (node (lf 9961448981879698046982) (lf 864785696119324716) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 1112473779885522958) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 8117234003248553295886) (lf 8120868889) (lf 8120868889)) (node (lf 17114816699) (lf 990906279042711600) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214797333) (lf 7896017195049270280216) (lf 2214797333) (lf 2214797333)) (node (lf 1466535) (lf 114361223086112) (lf 1466535) (lf 1466535)) (node (lf 70925010313249) (lf 8781713106670514438158) (lf 70925010313249) (lf 70925010313249)) (lf 70926889525345)) (node (node (lf 105014032031887) (lf 7084387486198430908456) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 1153057306910392380) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136354878750888) (lf 936836693758312474) (lf 136354878750888) (lf 136354878750888)) (lf 3326245)) (node (node (lf 3825541157) (lf 8412724206189379584058) (lf 3825541157) (lf 3825541157)) (node (lf 14362927238) (lf 8191048000041778364428) (lf 14362927238) (lf 14362927238)) (node (lf 141303419363505) (lf 8191201133424225517600) (lf 141303419363505) (lf 141303419363505)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9150593983432754987092) (lf 1417261) (lf 1417261)) (node (lf 131956429430928) (lf 8781388846397831544844) (lf 131956429430928) (lf 131956429430928)) (node (lf 2056403) (lf 8781650066171335786528) (lf 2056403) (lf 2056403))) (node (node (lf 114910844690577) (lf 1144046256412147824) (lf 114910844690577) (lf 114910844690577)) (node (lf 132503030849681) (lf 1153019920428040206) (lf 132503030849681) (lf 132503030849681)) (node (lf 1810525) (lf 8117288046444081840142) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 999913479102775356) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119859250970779) (lf 8265105198911463276568) (lf 119859250970779) (lf 119859250970779)) (node (lf 12416622745) (lf 114360215560228) (lf 12416622745) (lf 12416622745)) (node (lf 106993846205060452603936802) (lf 8781370836397368541204) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141303956250817)) (node (node (lf 123708011454609) (lf 9298167911833444024360) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325179) (lf 140751448465536) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 9445525683944693301274) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506487))) (node (node (node (lf 1220741) (lf 1008911876090257472) (lf 1220741) (lf 1220741)) (node (lf 11611185293) (lf 806222408020246540) (lf 11611185293) (lf 11611185293)) (node (lf 134705007206549) (lf 9445579719443640451084) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 9445579732637779984420) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 6641584554839210524696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1112518860265586708) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664186958) (lf 8117360104038119899150) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 129756332343404) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4093911053) (lf 9150341752166807830558) (lf 4093911053) (lf 4093911053)) (node (lf 12819325083) (lf 114361223217200) (lf 12819325083) (lf 12819325083)) (node (lf 2007269) (lf 8781442893991406600212) (lf 2007269) (lf 2007269)) (lf 3244301)) (node (node (lf 29140078370853) (lf 9298023798844391161900) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421857) (lf 6051171644292049518604) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332567834702) (lf 1071971070859132954) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195219))) (node (node (node (lf 106507) (lf 864777999537930270) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 990868890009886732) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167513) (lf 8707863078881247084556) (lf 5839167513) (lf 5839167513)) (node (lf 16712114361) (lf 936852088397725744) (lf 16712114361) (lf 16712114361))) (node (node (lf 84023517438318590189256710) (lf 8855211858086892765208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 1062947928685772826) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1144037465621479582) (lf 1153030365788504078) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841393) (lf 1153042464845594716) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 86441664369572614550798358) (lf 9150611968144450551838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810925) (lf 135803646214204) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711999717) (lf 1062963871201722388) (lf 16711999717) (lf 16711999717)) (lf 3391773)) (node (node (lf 6912548903) (lf 7084387492795500675124) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933327044768) (lf 936830095748923404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084202605) (lf 9445471644047699640352) (lf 70926084202605) (lf 70926084202605)) (lf 3408231))) (node (node (node (lf 87420906365063) (lf 864790094165835828) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819226767) (lf 806234502782550030) (lf 12819226767) (lf 12819226767)) (node (lf 991257) (lf 9445399576558056931342) (lf 991257) (lf 991257)) (node (lf 68727732019293) (lf 1153035865628344368) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 466969) (lf 9150395792063801491480) (lf 466969) (lf 466969)) (node (lf 2023615) (lf 990890335050367008) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 6051225691885624573972) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089857)) (node (node (lf 7010483411371519295630) (lf 9371783751342576058408) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671898681516) (lf 135804451602524) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7449976939) (lf 8781370839695903424538) (lf 7449976939) (lf 7449976939)) (lf 3457327)) (node (node (lf 11879653541) (lf 9150611983537613340730) (lf 11879653541) (lf 11879653541)) (node (lf 745551) (lf 6493974566855176880140) (lf 745551) (lf 745551)) (node (lf 16175177905) (lf 114362498154528) (lf 16175177905) (lf 16175177905)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 12550791341) (lf 9298167925027583557696) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 8191075021639542636556) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419117745) (lf 1153030366996463648) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 95668115996815) (lf 1035933477075992640) (lf 95668115996815) (lf 95668115996815)) (node (lf 8781505959783715618958) (lf 135802974748686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376087579) (lf 891797398144368654) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 8707863098672456384560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635278484) (lf 8486340027006813945880) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 1062947929088426016) (lf 1515577) (lf 1515577)) (node (lf 141302345474257) (lf 8117261028144852451348) (lf 141302345474257) (lf 141302345474257)) (lf 141304359002353)) (node (node (lf 1318945) (lf 9298023796645367906344) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 140750777376896) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 936838892781600794) (lf 16846266603) (lf 16846266603)) (lf 3309873))) (node (node (node (lf 1089541) (lf 92368640958504) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 9298194964217533874272) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 8117360102938608271372) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 891809494248849444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845490254913678) (lf 6641539518842936737816) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 132504104607913) (lf 738671706172063764) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709890978005) (lf 6936714440123032567822) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 8707854098070271393852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4093911067) (lf 8855446045267516456984) (lf 4093911067) (lf 4093911067)) (node (lf 12416524441) (lf 990890335318802468) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 936838892378947604) (lf 1876069) (lf 1876069)) (lf 9482770504547611443392)) (node (node (lf 1008911880453030032) (lf 9298239969427482083368) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356162593) (lf 1153042462899437660) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091565) (lf 8707709964190497603610) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))) (node (node (node (lf 319495) (lf 711652313672171544) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 806232303625043980) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376054807) (lf 1071965572361469964) (lf 6376054807) (lf 6376054807)) (node (lf 16443416757) (lf 1071965573972082724) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840614172431630340) (lf 8264898033328603856920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 806234503587856410) (lf 64324987297813) (lf 64324987297813)) (node (lf 140202833862875) (lf 936852086116024334) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358887615) (lf 1071977670881689692) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6241624085) (lf 8412526032412612132894) (lf 6241624085) (lf 6241624085)) (node (lf 4362575931) (lf 1062947930162167856) (lf 4362575931) (lf 4362575931)) (node (lf 1892455) (lf 8191201126827155750932) (lf 1892455) (lf 1892455)) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 9150593961442522431532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557105825) (lf 8117206980551277395980) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203907735787) (lf 8781650062872800903194) (lf 140203907735787) (lf 140203907735787)) (lf 3293533))) (node (node (node (lf 94567664820356) (lf 774711504548495400) (lf 94567664820356) (lf 94567664820356)) (node (lf 11142328850567662002214) (lf 1062947927746248716) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 712729) (lf 9445804899425009385484) (lf 712729) (lf 712729)) (node (lf 8523833403) (lf 9445579739234849751088) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 8264925054926368129048) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 792721498770374688) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 1153035863346642958) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 1153051260938616940) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357582479) (lf 8264925063722461151272) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 1062952878165819452) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712081637) (lf 8781650059574266019860) (lf 16712081637) (lf 16712081637)) (lf 3277089)) (node (node (lf 11745419399) (lf 9298023803242437673012) (lf 11745419399) (lf 11745419399)) (node (lf 1867988) (lf 5903651734897633214476) (lf 1867988) (lf 1867988)) (node (lf 16175194349) (lf 8191147090228696973344) (lf 16175194349) (lf 16175194349)) (lf 3244397)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 12550791331) (lf 9372026958916594040896) (lf 12550791331) (lf 12550791331)) (node (lf 6375989263) (lf 6493992581253686394892) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 1071971071261786144) (lf 2056437) (lf 2056437))) (node (node (lf 114908697059469) (lf 1144019868133081152) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446959) (lf 990890333842407438) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853147) (lf 8781343811501069385742) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 114362498383932) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 1153019921635999776) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564942032) (lf 6493974571253223391252) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304358904001)) (node (node (lf 123705863954585) (lf 9150539916047970631720) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 135804451684444) (lf 8523341855) (lf 8523341855)) (node (lf 1958123) (lf 6936768489915630878746) (lf 1958123) (lf 1958123)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 810740296400142376) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 9298276029010826690656) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 9445525676248111906828) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8781442902787499622436) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127763) (lf 8412426949922274918424) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 846775146168942612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123160135155924) (lf 8191093037137563779086) (lf 123160135155924) (lf 123160135155924)) (node (lf 9445872513900345000124) (lf 8781650081564498575420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241345557) (lf 9150666008041444212760) (lf 6241345557) (lf 6241345557)) (node (lf 11585104751533025091634) (lf 1112518861339328548) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1876195) (lf 8781388850795878055956) (lf 1876195) (lf 1876195)) (lf 3383707)) (node (node (lf 11208532131) (lf 9372080988917983051816) (lf 11208532131) (lf 11208532131)) (node (lf 35737953509409) (lf 1071986465699643500) (lf 35737953509409) (lf 35737953509409)) (node (lf 1135039063399415980) (lf 990900780008177690) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 1008889889079164952) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 806241099718197260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951430) (lf 1062963870664851468) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2040055) (lf 1071971071530221604) (lf 2040055) (lf 2040055))) (node (node (lf 117110136316053) (lf 9150341748868272947224) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 846775146571595802) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862815) (lf 8781496933888400261134) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106334) (lf 1153043563686133854) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 1153019922709741616) (lf 4094124077) (lf 4094124077)) (node (lf 15504007367) (lf 114362498056212) (lf 15504007367) (lf 15504007367)) (lf 3326223)) (node (node (lf 125906229469349) (lf 9372062976718496792620) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 9445372553860781031436) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773485231) (lf 6936714450018637217824) (lf 140203773485231) (lf 140203773485231)) (lf 3277151))) (node (node (node (lf 11543879812) (lf 1116985076229275688) (lf 11543879812) (lf 11543879812)) (node (lf 12819243183) (lf 1153019920293822476) (lf 12819243183) (lf 12819243183)) (node (lf 6510256153) (lf 6493920524759159963662) (lf 6510256153) (lf 6510256153)) (node (lf 16980598971) (lf 1062958375522631728) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 9371729699350954491928) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 108863664947232) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 9445723835731228196878) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590897) (lf 9445804944504986124382) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122608365609119) (lf 9150395800859894513704) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138605) (lf 1153024867290284083) (lf 106115557138605) (lf 106115557138605)) (node (lf 136355549855972) (lf 6493974574551758274586) (lf 136355549855972) (lf 136355549855972)) (lf 3227941)) (node (node (lf 2751782949) (lf 9371954894725486215220) (lf 2751782949) (lf 2751782949)) (node (lf 15302557828) (lf 891797398010150924) (lf 15302557828) (lf 15302557828)) (node (lf 16175194321) (lf 891816091050278944) (lf 16175194321) (lf 16175194321)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124076) (lf 8265105231896812109908) (lf 128655344124076) (lf 128655344124076)) (node (lf 15034097808) (lf 8117306059743079727116) (lf 15034097808) (lf 15034097808)) (node (lf 2056439) (lf 8781641058972081029152) (lf 2056439) (lf 2056439))) (node (node (lf 97317584773261) (lf 1144037460319125600) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524493969) (lf 1112518859862933518) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569883) (lf 6936696425724523053070) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719085) (lf 1071965575582695484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120409073901723) (lf 8855392002071987912728) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 846775147242684452) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564843680) (lf 8117288049742616723476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304224686305)) (node (node (lf 106113677861009) (lf 8486511172588747358248) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 135805525426284) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930661) (lf 8191147086930162090010) (lf 68727060930661) (lf 68727060930661)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 864785690951942188) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 9372063014101892137072) (lf 11879686285) (lf 11879686285)) (node (lf 14295916693) (lf 8191201122429109239820) (lf 14295916693) (lf 14295916693)) (node (lf 16980582645) (lf 8117414159328276348964) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 9297870665461944008728) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 114359142375444) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 6936768483318561112078) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 9445804925813288452156) (lf 2089087) (lf 2089087))) (node (node (lf 2214764557) (lf 9372062965723380514840) (lf 2214764557) (lf 2214764557)) (node (lf 12685107355) (lf 1112492473865175088) (lf 12685107355) (lf 12685107355)) (node (lf 16443613413) (lf 8117360107336654782484) (lf 16443613413) (lf 16443613413)) (lf 3293449)) (node (node (lf 1859747) (lf 7084387488397454164012) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288176160) (lf 5460875833932270125068) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 69826572574827) (lf 990906277566316570) (lf 69826572574827) (lf 69826572574827)) (lf 3260747))) (node (node (node (lf 891803995751956615) (lf 1116976280136253464) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1433647) (lf 135802974732300) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 8707854071681992327180) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 8781713118765142343716) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 7084324427007554584600) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460757) (lf 114359545028634) (lf 134702859460757) (lf 134702859460757)) (node (lf 140202699579551) (lf 999907978457628686) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 999920077514719324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 17044242358287) (lf 8486511167091189219358) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362575917) (lf 114361826246707) (lf 4362575917) (lf 4362575917)) (node (lf 131407143297191) (lf 1071965572898340884) (lf 131407143297191) (lf 131407143297191)) (lf 3277079)) (node (node (lf 8412526037914533249156) (lf 9150422825756193669166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 6493920523659648335884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144046262788341934) (lf 8191093047033168429088) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3539297))) (node (node (node (lf 9961593097067773902854) (lf 1008900884195442732) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221903) (lf 806232303759261710) (lf 131403519221903) (lf 131403519221903)) (node (lf 991329) (lf 8191020979543525720078) (lf 991329) (lf 991329)) (node (lf 16846250171) (lf 999913478297468976) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797333) (lf 8264952076524132401176) (lf 2214797333) (lf 2214797333)) (node (lf 1466519) (lf 114359947681824) (lf 1466519) (lf 1466519)) (node (lf 8657838113) (lf 9445795893325266255886) (lf 8657838113) (lf 8657838113)) (lf 70926889525313)) (node (node (lf 122606218076303) (lf 8264979106917989695528) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135012671898730676) (lf 13960265907) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 136355549855912) (lf 8117288053041151606810) (lf 136355549855912) (lf 136355549855912)) (lf 3457321)) (node (node (lf 3825606697) (lf 8486511182484352008250) (lf 3825606697) (lf 3825606697)) (node (lf 15436669062) (lf 8781343810401557757964) (lf 15436669062) (lf 15436669062)) (node (lf 132507191877809) (lf 8707709967489032486944) (lf 132507191877809) (lf 132507191877809)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 9150666041026793046100) (lf 33538393350181) (lf 33538393350181)) (node (lf 102157552558725185994768402) (lf 9445471633052583362572) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056371) (lf 9445732852826087604256) (lf 2056371) (lf 2056371))) (node (node (lf 792721505079378060) (lf 1135043455203901560) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318390276241) (lf 1152999578523328526) (lf 97318390276241) (lf 97318390276241)) (node (lf 68725987057749) (lf 8191075022739054264334) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 1062963873886076988) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119859250946194) (lf 8412679151501408124952) (lf 119859250946194) (lf 119859250946194)) (node (lf 16711622837) (lf 114361223118884) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 9445453623052120358932) (lf 15504023779) (lf 15504023779)) (lf 141303419248833)) (node (node (lf 864779649745617040) (lf 9371954888128416448552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819226783) (lf 1062970470351863900) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 891816090647625754) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522871))) (node (node (node (lf 1351813) (lf 1144037459110920259) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 1112467182681440268) (lf 15906218149) (lf 15906218149)) (node (lf 16443416725) (lf 114362497990668) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 114362498187300) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 6862945483724127797272) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1071955127537877012) (lf 1466515) (lf 1466515)) (node (lf 105784551419033653416149022) (lf 8191147080333092323342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634616894) (lf 130855843971182) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6241394701) (lf 8264925058224903012382) (lf 6241394701) (lf 6241394701)) (node (lf 16845856923) (lf 135803646115888) (lf 16845856923) (lf 16845856923)) (node (lf 1876133) (lf 9445525680646158417940) (lf 1876133) (lf 1876133)) (lf 3260685)) (node (node (lf 55528894308389) (lf 9371810775139363586092) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 6493893502061884063756) (lf 141300197744817) (lf 141300197744817)) (node (lf 110620845065368920025317422) (lf 1153035864151949338) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227993))) (node (node (node (lf 122891) (lf 1008893187614048286) (lf 122891) (lf 122891)) (node (lf 61027123601455) (lf 990890333708189708) (lf 61027123601455) (lf 61027123601455)) (node (lf 794711) (lf 8781650055176219508748) (lf 794711) (lf 794711)) (node (lf 17249018041) (lf 8117414165925346115632) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671562903) (lf 9150359763266782461976) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 738678303241830432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1144037465621446814) (lf 990906276761010190) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841377) (lf 1062971571809648734) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88521357615255) (lf 9150620975343705309214) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389107765) (lf 990895284127760444) (lf 8389107765) (lf 8389107765)) (node (lf 15504023721) (lf 1071971070456479764) (lf 15504023721) (lf 15504023721)) (lf 3490077)) (node (node (lf 6912598055) (lf 8264979113515059462196) (lf 6912598055) (lf 6912598055)) (node (lf 9445602263833815416992) (lf 8117234002149041668108) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856946225) (lf 6936768493214165762080) (lf 62129856946225) (lf 62129856946225)) (lf 3457383))) (node (node (node (lf 96217938927759) (lf 1135006071808557108) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040583343) (lf 806241099852414990) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449786155032) (lf 5903651735997144842254) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 70926889492573) (lf 8191345257408394657840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88520954929301) (lf 7084387477402337886232) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 990879886938439712) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 6493947549655459119124) (lf 123710025212065) (lf 123710025212065)) (lf 70926620958785)) (node (node (lf 8191075032088930599054) (lf 7822284270745919422504) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 129755661099116) (lf 4362592315) (lf 4362592315)) (node (lf 7315742819) (lf 9445453626350655242266) (lf 7315742819) (lf 7315742819)) (lf 3178801)) (node (node (lf 12416524453) (lf 9150620990736868098106) (lf 12416524453) (lf 12416524453)) (node (lf 876623) (lf 6936696424625011425292) (lf 876623) (lf 876623)) (node (lf 132507057660081) (lf 990900780410830880) (lf 132507057660081) (lf 132507057660081)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 15772016813) (lf 9371954901322555981888) (lf 15772016813) (lf 15772016813)) (node (lf 1925339) (lf 8707583855704349605900) (lf 1925339) (lf 1925339)) (node (lf 9445818464107209818288) (lf 990906277968969760) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95668115988614) (lf 1080969473349779520) (lf 95668115988614) (lf 95668115988614)) (node (lf 1450033) (lf 114361222938638) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 936833394418073614) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419772) (lf 8781650074967428808752) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101165338640532) (lf 9150422813661565763608) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362543157) (lf 1112518861070893088) (lf 4362543157) (lf 4362543157)) (node (lf 123709890896033) (lf 8707556838504631844884) (lf 123709890896033) (lf 123709890896033)) (lf 141304359002305)) (node (node (lf 2214846489) (lf 9371810772940340330536) (lf 2214846489) (lf 2214846489)) (node (lf 4228341791) (lf 120960238452787) (lf 4228341791) (lf 4228341791)) (node (lf 1941739) (lf 8117306067439661121562) (lf 1941739) (lf 1941739)) (lf 3326257))) (node (node (node (lf 106501) (lf 131951059927107) (lf 106501) (lf 106501)) (node (lf 59926672416781) (lf 9150666047623862812768) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 8191147079233580695564) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 936845490522554404) (lf 2007157) (lf 2007157))) (node (node (lf 936845490254913676) (lf 6862900447727854010392) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 132504104607889) (lf 738671710735466516) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103322218715) (lf 891802895702589454) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 8781641074365243818044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6241394715) (lf 9150593950447406153752) (lf 6241394715) (lf 6241394715)) (node (lf 16711622825) (lf 990882085961695268) (lf 16711622825) (lf 16711622825)) (node (lf 64328745918501) (lf 8117306064141126238228) (lf 64328745918501) (lf 64328745918501)) (lf 9482761497348356702400)) (node (node (lf 1335331) (lf 9372026945722454507560) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 1153057309057876060) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 8781496940485470027802) (lf 139104127590573) (lf 139104127590573)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 756688309945958424) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 1112477078286237708) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976631495) (lf 1153030365654286348) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 990906278237405220) (lf 991351) (lf 991351))) (node (node (lf 99516071190675) (lf 8412471985918548705304) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1112479278249050138) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025195679) (lf 8117414147233648443406) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358756543) (lf 1153042464174506076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6241624077) (lf 9150395795362336374814) (lf 6241624077) (lf 6241624077)) (node (lf 68723839311931) (lf 1112518862144634928) (lf 68723839311931) (lf 68723839311931)) (node (lf 13208400242012121219110) (lf 8707709960891962720276) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244303)) (node (node (lf 88255274414894044227608580) (lf 9298167914032467279916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 8190993956846249820172) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507192090799) (lf 8781713113267584204826) (lf 132507192090799) (lf 132507192090799)) (lf 3342685))) (node (node (node (lf 9664831620) (lf 837761899331797032) (lf 9664831620) (lf 9664831620)) (node (lf 91277957943850287122137102) (lf 1112518859728715788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885273) (lf 5682263785514463297550) (lf 8120885273) (lf 8120885273)) (node (lf 17114833147) (lf 114362498285616) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429708439) (lf 8855220865286147522584) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 806241101060374560) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 8191345238716696985614) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743073) (lf 1153052360450244718) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122606352326807) (lf 6862999535715749363752) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665325) (lf 1112518862949941308) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175112361) (lf 8781713109969049321492) (lf 16175112361) (lf 16175112361)) (lf 3293473)) (node (node (lf 15503581351) (lf 8855446060660679245876) (lf 15503581351) (lf 15503581351)) (node (lf 1736836) (lf 6051225687487578062860) (lf 1736836) (lf 1736836)) (node (lf 132507192107217) (lf 8707655924293503942688) (lf 132507192107217) (lf 132507192107217)) (lf 3260781)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 15772115119) (lf 9298276011418640646208) (lf 15772115119) (lf 15772115119)) (node (lf 7449731087) (lf 6936714439023520940044) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 1153035864554602528) (lf 2007267) (lf 2007267))) (node (node (lf 97317584773263) (lf 1080987065535823968) (lf 97317584773263) (lf 97317584773263)) (node (lf 11216124826914795126824) (lf 1112510063769780238) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967070931) (lf 9445426598155821203470) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 990900782289879100) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959676955) (lf 9298023787849274884120) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 1153057305031344160) (lf 4362543145) (lf 4362543145)) (node (lf 1013431976714698912) (lf 6936696429023057936404) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304224751857)) (node (node (lf 106113677910161) (lf 8265105207707556298792) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 122059750793310) (lf 12953575611) (lf 12953575611)) (node (lf 1925347) (lf 891809493577760794) (lf 1925347) (lf 1925347)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 1116985074618007563) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 9372063005305799114848) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820693) (lf 891816089708101644) (lf 6241820693) (lf 6241820693)) (node (lf 8389566549) (lf 9445525689442251440164) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 8486213926217247342616) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497287824) (lf 135802974797844) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 138553499295962) (lf 8707601871202370748430) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513899808129212) (lf 9445732868219250393148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4093861901) (lf 9298239960631389061144) (lf 4093861901) (lf 4093861901)) (node (lf 94905178124558541550665754) (lf 1071955128611618852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789605) (lf 6936768486617095995412) (lf 15369789605) (lf 15369789605)) (lf 3178761)) (node (node (lf 1351843) (lf 6862999537914772619308) (lf 1351843) (lf 1351843)) (node (lf 70922862469153) (lf 1112519965682810988) (lf 70922862469153) (lf 70922862469153)) (node (lf 1135037413930598572) (lf 999907979262935066) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 1026904287588679704) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 1112485874379390988) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951382) (lf 1071971069919608844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 1153035864823037988) (lf 2089207) (lf 2089207))) (node (node (lf 810731505810817156) (lf 9297915701458217795608) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 108863664898074) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202699612375) (lf 9445579720543152078862) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 1071986466974711916) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022454287) (lf 8265006123018195828766) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107771) (lf 1153057306105086000) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 990900779605524500) (lf 16040911047) (lf 16040911047)) (lf 3195157)) (node (node (lf 125906229502117) (lf 9372080991117006307372) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 5682263784414951669772) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144046262788374758) (lf 891802896910549024) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3318163))) (node (node (node (lf 1171471) (lf 1144006673993547816) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 1153057303689166860) (lf 11879702671) (lf 11879702671)) (node (lf 991317) (lf 891794099609436174) (lf 991317) (lf 991317)) (node (lf 17114816747) (lf 1071965574777389104) (lf 17114816747) (lf 17114816747))) (node (node (lf 1677910037) (lf 6862999526919656341528) (lf 1677910037) (lf 1677910037)) (node (lf 2023609) (lf 135802974896160) (lf 2023609) (lf 2023609)) (node (lf 8657838173) (lf 8707863079980758712334) (lf 8657838173) (lf 8657838173)) (lf 70926889590881)) (node (node (lf 87421577519247) (lf 9297969753449839362088) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 1153024870713393212) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117024664420122792) (lf 6936696432321592819738) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3260709)) (node (node (lf 3288670247) (lf 9150620987438333214772) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044231) (lf 936833394283855884) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194289) (lf 936852087323983904) (lf 16175194289) (lf 16175194289)) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 128655344107682) (lf 9150548947436481200212) (lf 128655344107682) (lf 128655344107682)) (node (lf 16107839632) (lf 8191093036038052151308) (lf 16107839632) (lf 16107839632)) (node (lf 2023635) (lf 9445723845626832846880) (lf 2023635) (lf 2023635))) (node (node (lf 114909770817677) (lf 1117024658647875696) (lf 114909770817677) (lf 114909770817677)) (node (lf 132503030849705) (lf 1071955127135223822) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 891800696679301134) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719069) (lf 1153030368875511868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 102265185853586) (lf 9150539907251877609496) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526453) (lf 1112492473059868708) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214430625952) (lf 8191075026037589147668) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224686273)) (node (node (lf 123705863905425) (lf 8855446054063609479208) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325103) (lf 130855843815534) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 8707655920994969059354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567))) (node (node (node (lf 1155205) (lf 1080958476085649452) (lf 1155205) (lf 1155205)) (node (lf 15906250925) (lf 9372081028500401651824) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 8707709956493916209164) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 8191201135623248773156) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 9371657641756916432920) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 135803645886484) (lf 1482931) (lf 1482931)) (node (lf 69825364451359) (lf 891809492772454414) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023726687) (lf 120960239321180) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 4093911061) (lf 9372080980121890029592) (lf 4093911061) (lf 4093911061)) (node (lf 16845873339) (lf 108863665078320) (lf 16845873339) (lf 16845873339)) (node (lf 1941733) (lf 8191147083631627206676) (lf 1941733) (lf 1941733)) (lf 3178765)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268019740704) (lf 5682236762817187397644) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69826572574767) (lf 999913476821073946) (lf 69826572574767) (lf 69826572574767)) (lf 3293515))) (node (node (node (lf 335897) (lf 1134990678645768216) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 114361222922252) (lf 26941189316623) (lf 26941189316623)) (node (lf 712789) (lf 8781641047976964751372) (lf 712789) (lf 712789)) (node (lf 13872528070710259515448) (lf 9445795905419894161444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080579607) (lf 8264916047727113371672) (lf 2080579607) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 135803645935642) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1144037465621479638) (lf 1062958373240930318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105473) (lf 1062970472298020956) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 9298167906335885885470) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140541) (lf 114361827221564) (lf 8389140541) (lf 8389140541)) (node (lf 9076870067985174806694) (lf 990906277163663380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395)) (node (node (lf 8412526040113556504708) (lf 9150593962542034059310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 6936642381429482881036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1144045712696983726) (lf 8707601881097975398432) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342691))) (node (node (node (lf 9961593105863866925062) (lf 1080958478233501740) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419407) (lf 720654013691068430) (lf 11745419407) (lf 11745419407)) (node (lf 794649) (lf 8707529813608332689422) (lf 794649) (lf 794649)) (node (lf 16846119099) (lf 1062963873080770608) (lf 16846119099) (lf 16846119099))) (node (node (lf 204821) (lf 8412526029114077249560) (lf 204821) (lf 204821)) (node (lf 1564839) (lf 135803645984800) (lf 1564839) (lf 1564839)) (node (lf 12987084341976450695200) (lf 9445804900524521013262) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889394241)) (node (node (lf 122606218043535) (lf 9150422822457658785832) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730668) (lf 16577593542) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 136355549839528) (lf 8191075029336124031002) (lf 136355549839528) (lf 136355549839528)) (lf 3359023)) (node (node (lf 10920724719606218145828) (lf 9150593969139103825978) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 126458200121478) (lf 9445426597056309575692) (lf 126458200121478) (lf 126458200121478)) (node (lf 17248952557) (lf 8781496943784004911136) (lf 17248952557) (lf 17248952557)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8855446079352376918102) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 6936768482219049484300) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781713116566119088160) (lf 1859795) (lf 1859795))) (node (node (lf 936836693155233932) (lf 1144050654458658936) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106114751766673) (lf 1153057303823384590) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 8707583856803861233678) (lf 6510321749) (lf 6510321749)) (node (lf 141304224522429) (lf 1071971073140834364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 981886983952621714) (lf 8855401009271242670104) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526441) (lf 114360216117284) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 6493992585651732906004) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171700960)) (node (node (lf 1008894837821472912) (lf 9298185926231953539112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114325167) (lf 1112518865097424988) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 936852086921330714) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359035))) (node (node (node (lf 1105927) (lf 1135039055815114819) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 806225706555179020) (lf 12684992653) (lf 12684992653)) (node (lf 1098999269653364884) (lf 990900779068653580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549813) (lf 990900780679266340) (lf 16980549813) (lf 16980549813))) (node (node (lf 3556941843) (lf 7084306412609045069848) (lf 3556941843) (lf 3556941843)) (node (lf 1482805) (lf 1112519959777230868) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 8707655914397899292686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985967) (lf 140751448621184) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6241624097) (lf 9150368773764572102686) (lf 6241624097) (lf 6241624097)) (node (lf 9224227824150620029082) (lf 990890336124108848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 891816090244972564) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 88253503491431971867082756) (lf 8855392013067104190508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 6936615359831718608908) (lf 141300197744801) (lf 141300197744801)) (node (lf 110621361578709332567638062) (lf 8707854079378573721626) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178845))) (node (node (node (lf 221195) (lf 1116979578671136798) (lf 221195) (lf 221195)) (node (lf 61026184060943) (lf 990868891822161932) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967255) (lf 9445732841830971326476) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 8191201142220318539824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429659287) (lf 9297933715856727310360) (lf 14429659287) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 806234503990509600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1144036915530088606) (lf 999913476015767566) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841345) (lf 1071978771064406110) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357615247) (lf 9298275992726942973982) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107757) (lf 1112510066856788028) (lf 8389107757) (lf 8389107757)) (node (lf 16712081639) (lf 1153035863749296148) (lf 16712081639) (lf 16712081639)) (lf 3440927)) (node (node (lf 11745435815) (lf 9150422829054728552500) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 8707529812508821061644) (lf 680003) (lf 680003)) (node (lf 70926084202545) (lf 891809493980413984) (lf 70926084202545) (lf 70926084202545)) (lf 3539303))) (node (node (node (lf 783713206245908614) (lf 864793392700719162) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040452239) (lf 1112485874513608718) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 6051225688587089690638) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8707854091473201627184) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101715631349909) (lf 7896044216647034552344) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023591) (lf 1112510064977739808) (lf 2023591) (lf 2023591)) (node (lf 141302345490641) (lf 6936669407425293664276) (lf 141302345490641) (lf 141302345490641)) (lf 70926084087873)) (node (node (lf 8191210140627843104918) (lf 8265006128515753967656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 135805525344364) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 6493992588950267789338) (lf 8255283307) (lf 8255283307)) (lf 3211569)) (node (node (lf 12416589993) (lf 9371909865326282195008) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 891800696545083404) (lf 647179) (lf 647179)) (node (lf 17248952529) (lf 999907979665588256) (lf 17248952529) (lf 17248952529)) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 12550774947) (lf 9150666030031676768320) (lf 12550774947) (lf 12550774947)) (node (lf 1917146) (lf 8781370831999322030092) (lf 1917146) (lf 1917146)) (node (lf 111830139851395718072385586) (lf 999913477223727136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520417992845) (lf 1116998270368809024) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941189365801) (lf 114358739722254) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 8117261024846317568014) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 8781713125362212110384) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808427158) (lf 9297996766251510611992) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639465) (lf 1071955128343183392) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 8781343814799604269076) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969537)) (node (node (lf 10625756967207516225560) (lf 7896161319033439420456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 120960239165532) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 8707601877799440515098) (lf 16040943843) (lf 16040943843)) (lf 3375413))) (node (node (node (lf 172037) (lf 954846689523949592) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 9298240000213807661152) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 8707655913298387664908) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 8117360116132747804708) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 7084261376612771282968) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 806241100255068180) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103322218709) (lf 936838891976294414) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 9445723861019995635772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1812111373) (lf 9298167903037351002136) (lf 1812111373) (lf 1812111373)) (node (lf 16711622809) (lf 1112510065246175268) (lf 16711622809) (lf 16711622809)) (node (lf 1603345245797105700) (lf 8191093040436098662420) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3162371)) (node (node (lf 2617548835) (lf 9298275998224501112872) (lf 2617548835) (lf 2617548835)) (node (lf 70922862567473) (lf 1062971569863491678) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135039063399416036) (lf 9445579727140221845530) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408193))) (node (node (node (lf 2617368583) (lf 774702708455473176) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 806234502648332300) (lf 130304007577741) (lf 130304007577741)) (node (lf 118211661586583) (lf 990906276626792460) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 999913477492162596) (lf 1040503) (lf 1040503))) (node (node (lf 117110136283283) (lf 8486258962213521129496) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 806241100657721370) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202833862871) (lf 8191201123528620867598) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 1062971571138560094) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10478164998020239933460) (lf 9297969747952281223198) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 4094124085) (lf 1071955129416925232) (lf 4094124085) (lf 4094124085)) (node (lf 1612353544697692198) (lf 8781496937186935144468) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3260687)) (node (node (lf 95119098552453) (lf 9298239971626505338924) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728417) (lf 8707502790911056789516) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735783) (lf 9445804907121590779930) (lf 140203907735783) (lf 140203907735783)) (lf 3162463))) (node (node (node (lf 94567664820356) (lf 963862688898400296) (lf 94567664820356) (lf 94567664820356)) (node (lf 11142328850567594819598) (lf 1071955127001006092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794709) (lf 5903624714399380570126) (lf 794709) (lf 794709)) (node (lf 16980599019) (lf 990900781484572720) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 9150368770466037219352) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 792721503333777440) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 8707854072781503954958) (lf 8657838175) (lf 8657838175)) (node (lf 70927023743041) (lf 8781650099156684619868) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 105014166282383) (lf 7084360464600666636328) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 1071960077420576828) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711983273) (lf 9445804903823055896596) (lf 16711983273) (lf 16711983273)) (lf 3178789)) (node (node (lf 8486285992611741450374) (lf 9150593965840568942644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1867908) (lf 6493947545257412608012) (lf 1867908) (lf 1867908)) (node (lf 132507192107185) (lf 8781442900588476366880) (lf 132507192107185) (lf 132507192107185)) (lf 3309933)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 102266259734690) (lf 9372062987713613070400) (lf 102266259734690) (lf 102266259734690)) (node (lf 132506252353681) (lf 891802895568371724) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007251) (lf 8191345248612301635616) (lf 2007251) (lf 2007251))) (node (node (lf 114909770817679) (lf 1117015862554853472) (lf 114909770817679) (lf 114909770817679)) (node (lf 11216124835161333678124) (lf 999877190588547086) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846151899) (lf 6051252710184853962766) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 999907981544636476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107160603) (lf 7896161310237346398232) (lf 6107160603) (lf 6107160603)) (node (lf 4362543129) (lf 806241101328810020) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564941984) (lf 891800697081954324) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751841)) (node (node (lf 123705863954577) (lf 8855401018067335692328) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575599) (lf 135804585902174) (lf 12953575599) (lf 12953575599)) (node (lf 2056427) (lf 936845489851465754) (lf 2056427) (lf 2056427)) (lf 3506485))) (node (node (node (lf 2483200005) (lf 1116985074618228776) (lf 2483200005) (lf 2483200005)) (node (lf 11879686309) (lf 9372081019704308629600) (lf 11879686309) (lf 11879686309)) (node (lf 14832804051) (lf 936852085981806604) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 891816091318714404) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 8855148807692109463576) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 114359141818388) (lf 434227) (lf 434227)) (node (lf 138553297944788) (lf 8781388847497343172622) (lf 138553297944788) (lf 138553297944788)) (node (lf 9335178535360133824700) (lf 8781713131959281877052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6241345549) (lf 9372026936926361485336) (lf 6241345549) (lf 6241345549)) (node (lf 12819341499) (lf 1153019921904435236) (lf 12819341499) (lf 12819341499)) (node (lf 15906676963) (lf 891809493175107604) (lf 15906676963) (lf 15906676963)) (lf 3211529)) (node (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 1153051258992459884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399366828) (lf 1062958374046236698) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 1035911486843437080) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 846775145632071692) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108003719927611542) (lf 1153035863212425228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 8707854084876131860516) (lf 2023655) (lf 2023655))) (node (node (lf 954846693886673028) (lf 9371702677753190219800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 114359544471578) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099679) (lf 114362498007054) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 1153051260267528300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52229017165851) (lf 9298023791147809767454) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362575925) (lf 108864269082684) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 999907978860281876) (lf 16040911015) (lf 16040911015)) (lf 3227925)) (node (node (lf 6641602578041397330052) (lf 8486313017503677579310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 5903624713299868942348) (lf 141300197630113) (lf 141300197630113)) (node (lf 1080995317913796782) (lf 936838893184253984) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3342687))) (node (node (node (lf 43433863667727) (lf 810742500590780460) (lf 43433863667727) (lf 43433863667727)) (node (lf 16040468655) (lf 806229005224329230) (lf 16040468655) (lf 16040468655)) (node (lf 696345) (lf 936830095883141134) (lf 696345) (lf 696345)) (node (lf 17114816731) (lf 1153030368070205488) (lf 17114816731) (lf 17114816731))) (node (node (lf 204823) (lf 7084360455804573614104) (lf 204823) (lf 204823)) (node (lf 1564851) (lf 114359947124768) (lf 1564851) (lf 1564851)) (node (lf 6510321697) (lf 9445732842930482954254) (lf 6510321697) (lf 6510321697)) (lf 70926889590849)) (node (node (lf 122606218076311) (lf 9371756729744811786280) (lf 122606218076311) (lf 122606218076311)) (node (lf 864795044787683500) (lf 1153024867290767420) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 131956832239784) (lf 891800697484607514) (lf 131956832239784) (lf 131956832239784)) (lf 3309861)) (node (node (lf 3288670245) (lf 8265006138411358617658) (lf 3288670245) (lf 3288670245)) (node (lf 15436792007) (lf 8117261023746805940236) (lf 15436792007) (lf 15436792007)) (node (lf 141303419363537) (lf 8117414157129253093408) (lf 141303419363537) (lf 141303419363537)) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 128655344124066) (lf 8855446078252865290324) (lf 128655344124066) (lf 128655344124066)) (node (lf 131956429430928) (lf 8707601870102859120652) (lf 131956429430928) (lf 131956429430928)) (node (lf 2056419) (lf 8707863089876363362336) (lf 2056419) (lf 2056419))) (node (node (lf 114910844559501) (lf 1135039057157390448) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751783057) (lf 1112519959374577678) (lf 106114751783057) (lf 106114751783057)) (node (lf 9224371956933029675162) (lf 936836692953006094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719037) (lf 990906279848017980) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 119857371898002) (lf 9371900836136794882072) (lf 119857371898002) (lf 119857371898002)) (node (lf 12416622761) (lf 135802974928932) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 8707583860102396117012) (lf 6913040483) (lf 6913040483)) (lf 141303956250849)) (node (node (lf 123708011454617) (lf 9150593959243499175976) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 135805659644014) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 8781442897289941483546) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473719))) (node (node (node (lf 11074183301) (lf 1116987273641484332) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 9372081032898448162936) (lf 12684992677) (lf 12684992677)) (node (lf 14832803989) (lf 8781496932788888633356) (lf 14832803989) (lf 14832803989)) (node (lf 16712114357) (lf 8707709969688055742500) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 6346436649659320827928) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 990890334245060628) (lf 1532083) (lf 1532083)) (node (lf 69825364353055) (lf 936845489046159374) (lf 69825364353055) (lf 69825364353055)) (node (lf 69826438225983) (lf 122059750948958) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6241394709) (lf 8264898036627138740254) (lf 6241394709) (lf 6241394709)) (node (lf 138001394393243) (lf 135802975027248) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676901) (lf 8707655917696434176020) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 29139809902627) (lf 9150449846254446313516) (lf 29139809902627) (lf 29139809902627)) (node (lf 96718788228420168508112928) (lf 5903597691702104670220) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826438291503) (lf 1062963871604375578) (lf 69826438291503) (lf 69826438291503)) (lf 3342667))) (node (node (node (lf 1188972293469028356) (lf 1143997877900525592) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 61026184060967) (lf 135803645820940) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120885333) (lf 9445723834631716569100) (lf 8120885333) (lf 8120885333)) (node (lf 17249018101) (lf 891816092124020784) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838725143) (lf 8412490000317058220056) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 990890334647713818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008928926708973726) (lf 1071965572495687694) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841401) (lf 1071977671552778332) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52228882882575) (lf 9371954882630858309662) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074925) (lf 114361826730044) (lf 4094074925) (lf 4094074925)) (node (lf 16175128805) (lf 999913476418420756) (lf 16175128805) (lf 16175128805)) (lf 3195163)) (node (node (lf 3154452519) (lf 9298167915131978907694) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595480224) (lf 891794099475218444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974385) (lf 8781388857392947822624) (lf 1974385) (lf 1974385)) (lf 3424613))) (node (node (node (lf 9961593105864873598986) (lf 1008901983707070510) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040452263) (lf 1112477078420455438) (lf 16040452263) (lf 16040452263)) (node (lf 8120967193) (lf 8781316789903305113614) (lf 8120967193) (lf 8120967193)) (node (lf 2072701) (lf 1071971072335527984) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 8486313005409049673752) (lf 270361) (lf 270361)) (node (lf 1564823) (lf 990879885126164512) (lf 1564823) (lf 1564823)) (node (lf 123710025212113) (lf 5903651739295679725588) (lf 123710025212113) (lf 123710025212113)) (lf 70926621089889)) (node (node (lf 122608365592719) (lf 9297996775047603634216) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135011022429913260) (lf 120959568076892) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1925227) (lf 8707583863400931000346) (lf 1925227) (lf 1925227)) (lf 3440943)) (node (node (lf 11879653543) (lf 9298167921729048674362) (lf 11879653543) (lf 11879653543)) (node (lf 126458200121478) (lf 6051252709085342334988) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177937) (lf 9445579730438756728864) (lf 16175177937) (lf 16175177937)) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9150593984532266614870) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 891809492638236684) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 9445795903220870905888) (lf 1859763) (lf 1859763))) (node (node (lf 936845489248256140) (lf 1144052853481914492) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132504104607917) (lf 806229005626982420) (lf 132504104607917) (lf 132504104607917)) (node (lf 8389402717) (lf 8781370833098833657870) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 1153035866433650748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214813717) (lf 9150548914451132366872) (lf 2214813717) (lf 2214813717)) (node (lf 12953526425) (lf 135803646017572) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 6936714443421567451156) (lf 15772475619) (lf 15772475619)) (lf 9482770506747171700928)) (node (node (lf 1008911880453079192) (lf 9150620980841263448104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 1071977669606621276) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091621) (lf 8117414153830718210074) (lf 139104396091621) (lf 139104396091621)) (lf 3522875))) (node (node (node (lf 122887) (lf 1144046255204073539) (lf 122887) (lf 122887)) (node (lf 15906349229) (lf 806229005090111500) (lf 15906349229) (lf 15906349229)) (node (lf 1761367) (lf 999907978323410956) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 999907979934023716) (lf 16443547861) (lf 16443547861))) (node (node (lf 3556974613) (lf 7822176175558769311768) (lf 3556974613) (lf 3556974613)) (node (lf 31339638464533) (lf 806232304564568090) (lf 31339638464533) (lf 31339638464533)) (node (lf 105785658228184424395685918) (lf 8781442890692871716878) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358985951) (lf 999920076843630684) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 4093812749) (lf 6862999530218191224862) (lf 4093812749) (lf 4093812749)) (node (lf 1548349) (lf 999897535378866224) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 936852086518677524) (lf 15906676901) (lf 15906676901)) (lf 3326221)) (node (node (lf 88255274414894044227608610) (lf 8855401020266358947884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 891790800940285964) (lf 106115557171377) (lf 106115557171377)) (node (lf 110621361578709332299202606) (lf 8781641055673546145818) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3195229))) (node (node (node (lf 1155085) (lf 1134993977180651550) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 1112510063635562508) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272537) (lf 8781713105571002810380) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 8707709976285125509168) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 9371720692151699734552) (lf 10671546515) (lf 10671546515)) (node (lf 516153) (lf 738678307805233184) (lf 516153) (lf 516153)) (node (lf 1843297) (lf 1062963870799069198) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 1153043564357222494) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 105014166282395) (lf 8855211866882985787432) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919687724) (lf 999902483382517820) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16175128745) (lf 8707854076080038838292) (lf 16175128745) (lf 16175128745)) (lf 3490079)) (node (node (lf 15503532199) (lf 8265006135112823734324) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 8781316788803793485836) (lf 811075) (lf 811075)) (node (lf 70926084186161) (lf 936845490254118944) (lf 70926084186161) (lf 70926084186161)) (lf 3178861))) (node (node (node (lf 86871083442310) (lf 1135009370343440442) (lf 86871083442310) (lf 86871083442310)) (node (lf 131403384938639) (lf 846775145766289422) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 6493947546356924235790) (lf 6376104027) (lf 6376104027)) (node (lf 70926889361469) (lf 8781641067768174051376) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 828750302635278484) (lf 8264979098121896673304) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 999887084515123232) (lf 2023575) (lf 2023575)) (node (lf 123710025113761) (lf 891797398547021844) (lf 123710025113761) (lf 123710025113761)) (lf 116061638510497148659695712)) (node (node (lf 8191210140627843104910) (lf 8855301938875533361192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 130855172726894) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 6936714446720102334490) (lf 16040960235) (lf 16040960235)) (lf 3244337)) (node (node (lf 828759099802173604) (lf 8855446067257749012544) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876611) (lf 936836692818788364) (lf 876611) (lf 876611)) (node (lf 17248952497) (lf 1062958374448889888) (lf 17248952497) (lf 17248952497)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p29619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea67d49015200e3a3c745840901163a4c805d01d00c9401e80a8fa92016407c1d28135200e022c0328991002a353c040840904fa354a803c13d026a048c1fd8eb71d72404c6a58eb52022166401880af0916052c3f087e50236203c3f883290ec21e841af82bd200d407e6fc8dfd011610240328e01203b00547c8501b802e046a80ad01520333a446169017844a3f2280acfa907f640147d583a51fee04e409a813d187e31045eb8c3d0b3202bc358848b0fc21f940a5811b101e1fc419487610efa1e841af8291057a401c01b900983de303a803c0cd01d613a40c34fab97fa3eac09f8dfb1f0e343a7d4d0071f5237ac745808b1322019469e8015023e01fc0b98d9a9f53401c80481732026022c4c890151f5204d467f5015824604a468750139bf2048c6d45009a00e40240918135027a4044045807f002a0192808cda91a963f2c75a500f8bfa105a806c2391e61402e10c821b0446390475c808b1e6140268038df91bfe3efc04582230fc2020c40782530efa0a3c1d38e030bfa13f420b5007a00e37ac6168121026604ec6cd8d3d1d1a05cc7e55007a00e05cc7fb8d6f025a2ff2803d00717fa3fdc09a84911e722f5a803c139028a04b409f8dfb1ade3f2c68750058446088462050038a76074a39fc7a30e7d400627d84851e753ffe24284069ffb09f42c582171ff700740404ff98bd21af42e847638fe21d8a7fbc13902462faa7d3c58b042e3e9c10947bf901e1efa7fac5e91fe7162c2e84ff1890a3f8a7f7c52307d53fb60438feb84fa020a7f4cecf1f9231127f3cecd1f92310a7f2c0871f82005403f4fe38b16101a7f0c48509b13f7e05280829fbb121436084f909b13f6e13e8fd98b163d127eac4fb1fa93f5e7c38c6c9fab121426c84ab095a1b1c7e9c63b0d513f4601a8fcc9f9f18e42b64fcd8a760f9a7e5c0af0d613f260128fb69f8f162c10b4fc5815e3f0e24881169f7b0fec7638fbd1d1d3f0604380649f7f0fec6ff8deb1f7b088c2cc4fbb8e6e1f841fd859918823ee601280609f6f0fec7cb4fb58ca2193426e4fb38ca2193426a417782ee0e740424fb184e602027d7c1691f253eb619981189f5705145fe4fa982d205cc6b74fa7835a09427d2cfa5193205cc6b94fa582d205846434fa3835a085a7d0c6c109b11a2e34586970c453e7e11b8f9d835a07427cbcf9700c13e6e7c187c2877b0ef41e683009f330aec15c80209f2f3bd42cc4f9583de06f27c9c27d01093e4613e80809f1f1f343c14f8d82ba045a7c5c16909ad3e267c48ed909c23b7a7c4c4e709da3b4a7c3c039086e0f927c2c16302ce0c022a2c1d90a893e0e3e687e69f03101426b4f7f8b86101a7bec0e108993d5632683991ea91b3e32686ce86d30da47bdc66b0d513de63a0880d0e593dde27d84ac8f6f1edc201481987260f4a398c8030e611fee3fd88189eeb203c3f04f0d8c963c327b9c3271e190cb6158832c9ee30bac17381789edf1e947b6c81b10313dae17b83d8902f107422747ab8f561eb440b478b90161e2a3cec81b0f393da65ef8f678242341a7b2c5290c4505fe0bf82c68ebb177c2ee8ee086270ac41c2810d0c8a0c4c06a875c9ec70e441ec4f618c321aaa7afc39d0b9d167e31c859e85470c741c982a307a5262e31e82da8ebb0564171898b0eb91e460a18bee8e531ca43c842c7855e0b1a7aec64d0cca1b2a3fdc81b10091dce3fd8772893b030424e810d1a053d6e3d488099016202216ec2b505b93d6633286a88b3f167c354417f8f12201a0bdc17b05ee05fa7abc12b17c533f667e812f1a811ffe39487aa8fb71fec3ed472b8e561ffc3034789902a1e227aac6710d9d1e4e395879305c53d4e09d8cf69ea3190416d4f4f825e048468942d7856a0b5a16dc2b505b53d3616881d29e971984195c2b106553d2633286cc9e8f16147a2c1ad04211d463f887508d63122c08b42d5856a0b52356c6b10c161ab27a1c967068e25c2781c65101ba107422643db8c761aba1dac37d076a0b8c78187a48213182c30c843c82030424175810087af0f6c17383d69e8326144be86e113013cfe5028a290df228b279eca0714621b745194f3b886e12aa79cc0af022d3cde01a80649e6b264408243cb820e05ac18043bb87960eec1804f33849a3cc60198066932300c4032498d806a0f9a3bbc26505c61ddc4c5c80b0f29262601a80669223244417b86d08ef31fec3bc49878646037408349158d8213f42e8840509a92446326844d0c321b2a229c911122a247c229892488d311a44c8899708a6262a234c469131a115c4c4446988ba11a44c349119e5e246422b89109e5f1174234890e9e5b00b410e80611e570a34794c737101e1df2793c26f0b9d3c9639d8f238fe21f02790c6390c453c7e2c284069e3b15fc203476f8f9a1dba78dc48d0c450cc6198815f02293c6612e80749e2f12442034f1583d21dae016876b00c13c4e2f5841480c301640304f11812e3c2a787c5f70b513c36319865c80eb016c03a4f0b8466019a784c26d01013c1e18f83d89e0b176c2cb4f0390361e4a780c01d1dff15341f94efd80320f9a77dc5e508293be639a8ef7901a1d023aac80d0ea93bd63f387cd0e791dae0e087390c5b200c3b5449b893618b43434ef3873219c419e4ef1863e064c0834eef83ca1552776c1fd03ee0c022a2c5170a89) (ReplayFast.packedGroup 6 0xff40378cd31bfa380c04590310d063b1428484fd20723afc1d284091d8617bc14280f710a2221418f83d105ee3cd2701d02b028a40ac8188ec50a1204e481c474d901e1d326fec06f19a60ff46fe90310eca3b3a6fec06f19a640c43418ec50eca0ff2669c3fd00de41246fe90591d8e19f482b867d0826025466982851c06102c66c8c950bde0e9427480f713fe248c778831f20b70bdc1e84e039c06334a82ccdfd07fa412e0458f369bfb41241fe806f1bfa3b1c33e904b20af140c66c840b1d953b1e66a840b1d8d412e33e904b19a7334c205840919ad334e669840d1d91412e701840b209e3362701d04f1d9537f61fe8dfd1882380c28281391bfd380e6fe90491d8e10247668c4116f62df41fe806f0cee3fdc2458daf0242380a7fbd04b09513b4621a842f2069380e8288dfe9bfb0ff4037867d1bfa14142818e03027231126fec06f0cfa41241fe90511bfa3b447f1848b1fed3b4633e87651da1415621b904c9fdf165c21b80391fdd414e01d83e6a0a3023c7bd4dfd9bfa380c2048e01209f17bc208504d80720faa825c435085e40da824c3fd00de19dc823c4f7207941162f58410a087200c3a750418116104a817c58d080d40762c78782a023101c3c1c58d0c451d962fe841087fb01bc33b83fd1d7240bc11186830cfa41040b78eb70816333c80e86771bf20e94808814b2026122c25684df01ee061c3b287cd0f060a440f79042a02337e4809810b026a4042821cfd11c75410675e903f89f240f624284aca0773afc3418ec6a07337fc3418dfa9fe709f47f9501d9f82021c80e4439887210c481bd035080d205e3288816a06b16242c3862287fb01bc1fe902ea06705a41af50318cfa19fc760502f9d721a0c75a502d99aa1a0c668502b98821a0c61e43fd80de0ff475c8c3b0cfa3af42839005091640a60968da8a03f00541f350058cee12b27f3c43709613ea610b801d01093dde33b8f59890a3dda798c3bd0602196c39247e19de6085a1fecc3b027237e20b7cebb08123ada037cfa900de33047488e8b08163a3c0b78c2d07fa3fa46f547c1812a104a1fec06f1d163ea46608e911e623a340b78c2d07fa087c7e88e2e87fb00fc0b78c2d08163a3c2068e9307fa0fec1fc85990fbe1f843f2880d101e1fc43a087610f8213bc2508137024a10ac69e8d9b0062124405780cf022e03ac0a5818700e20eb412990291d293cc60378fa916a333042058e8f081a3fc47494b4f890a3f747ac84d882df102c747840d1d262d3c5a882251f6e008c016802b1c5e34f41f283e7086610ec2988623091e1624203406f82de3cc40374fa189da1282798c2190436088c8028eb91c820254798406f82de3ea40378fa1012a26447f3840b1fae407c75f81431a9d407e0b78fa100de3fa604a90069fcf02544c88c6d1fae050c6684fd7812a3dea7d0cfa9199e102c75b840d1d763e8475a858b02623c5c6d44fbb892204627d0cfa9199e05bc01f83fb1d7216643ef880d0e82102c75b840d1d7613ec24284ad095618ec7d086a90b123ffa7d0c63b199e102c75b848509f6103475d8b7316ea0ff434486c11fba13540a5816b02c21074038833d0c46094c2c3894f8366085a1afc5011f4101be0b78fa906be01bc4a7840b1ef6104c27f8fba9f7b1b2426c4fbb987e051475f4f7b8a0a104a4a7ccd5177e3edc0a2802b1fae3342037cfa902de0d7c7dd880f0efa3dec206840b1fce407c7de828f0522094c037858b1f923ffc356894f0312063402a890c929f253c0c9805511653ef60b78fa906be3dec01f840b203e13fc2068fe71f76203c3a183fd07420e9c7f48fbd029601c412990298b163f262f786c10ba13ef62f786c11fba1c8426c87230cd23eae31986ae9ef733547e48bbe86bf30ec6678145025a04fc2058eb51b52352c75b848b09f63cea0b7c16f06be086c1118fd11c810d7e7bd813d026a048c1d2816f1f520fec1af840d08163f447d58fbd0ef93eae14890270b163eaa7dfc63b0c453eae0f78e3d1b021e86245840686bf0fec66a8c8318da33442cc80af0062122c3f2811b0fe20ca43d0835f057a10dc0694f7b82de3ea46fc8c951f7e1f84407877d081a38047bd828f0522094c0f78dcd0b163eaa813c1ef1c853ef640787e10b323ef47668daf2047162c78b4fab84723d127bdc40b1bfa103470083a71c0624562f784fd082105be7d4816f1f5604d409e8ff702722f5c61e8c3b177e02bc245840d0816046c6218c3f09ee105c25584ad0bde10e47bd416fa00a3ea414283fb01423eac09a813d074a3fdc09c8bd7187a2efc5298c41015e122c206840b0b321ac408d8c43187e1f840b784f7101e12ac256877d087210c4335828f0d52113c12985ef12293b4676584091da1406618f83d09f533ea480c80872046019400a807f010205a413e8e8f08123a4a811cfa92032021c4c88065002a01fc040816902ba09f481181291b5a10246d850239aa610246a750218a12105a80cd0191f5240148139023204205748148409205640b45f58fc91b5d40b60478131025a30f428285eb082d40ae621812d1b6140a661f812d1b5940867d4900520464084813d00502d23eec407877d2046023c27f80830342409612983a1051d408e75c8fc9187540860478083203e102413e8fe6a03f3b1c7e48c3ea02b023c803c4ff0825)) (q (ReplayFast.packedGroup 6 0x3a2a407c07500ee00f474581551b3a1ac43f383f08a9f0ca4407848300e6001408841e78a9e079a40dc0610056205679d8d3e8feb3a6c1e580130fea3fc474e47f5890a13ec12e84d90d66204c3f687f520ea1d2c030800100e912d639a8ef70e7a1fcc02c857904ba204c03a8077096a00243cb48138af209742de480f8296042c0aa906d1d3213ec7f0480d9d16202e0268efe9007013403f480184da020a3f8c03f0e6a3bdc03a47eb811a1f5e03f87d5809a3a2a1e5ce9b043208ac1128e311cb2004c0d68feb1d3a10242068e8b1d32330c0b4804d04da0212189c0db079506160c283128fa316247fc45458c9215123e3c1271e9d1eb632689108cab11dc79745478c92151a322c6450ca91aee32386ba8d73191c35c411180ba044203bc05b00ed0b1615782c485930abc164407180b601c2039c05b00e51e7e3d6879e8ea7202c3a947a390161f5a3b8c7a30ee11d2e3d1874a8837203c20d47af901e1eba3b4c80f0ed11d6e3e8875a8f7720544094759902a1d623bac81b0ee903663f880d88f731fc441047b590061eea3cbc80d0f2d1ece40687ea8f6320343e346079002181a28cc7d50a31106e3dc841a88071ecc20147af8f62100a3ccc7b508051e5e3d7840285c71e6417147958f2e0b8a3a9c79505c503663a980d89ddf192c7b947e7884a3df23e6c64d1e910a8e38582a28d97193436546d38c9a1b4a366c64d0d991b4632686d081730aec05c465d8c96197216cc2b505b11f2e3278eee8aab193c2aa444b8ca2112a226c6510899114632884508e9f08ec7a340139cb2004c3a0d013185d004e7458e5900261cde046804d1e111c9e3f782cf8fe21f2a103c01f040e046a009ce8b19863a6c02c8b5916aa00fc012909b002602bc358814b02be056c0398743101e1cdc030822b1c6200dc0d6802100a206de18080fd059e0332009ce9b002634fa053c1f903a1004e012803f00b203d484f8e310456018439e87350e6e1ce43e6880d101e200c3f387270e821cbc3a7807300ae052c3588017014e0f941f3842b0a46030c2cb81b707fe004a84fc03b1f99427601d84350a820faa84dcd9d024e426283fc48920fd14b65ac8b550432073c0e886410a5a0cec31150999f0e34fa84bc52b0c451fce3e687f2a12714ac29c8622a0fb1ad42de4f8b890a13ec7c5502989f63a62809c0931e6d3ff60d68feb8b1609bc108435f8a06105a0b7ce8b00de41f40b785d720260d7c5b98feb02ba3ff27f5d07d02de3fac1afd01300de41f40b785d7010e30ec1af815d20510d7e0438c3b06be424c84ac1451d69424e358801b1f2509fe025827f01010d7e5b9835e9ffb3bcc7fe50918c721aba847c41f092d404e8098df9211b04f475a508b82da0c0283fc4870c45404e83e816f2062404a779cef31fe53e6e7cd859a8f370b8c3d6879aa0fb01bc83f907d00dd3eae3908fab0e4541f62eb907d0d823fca3abc80f0ead422611c8fdaa10f421c098813d1ae1421e70281231b65421618e83d0929f16344a750838602012c13a80848a3715d42b9851b0aa9420600a83eaa0ff3ae42ef8ebca0fb3ae483dc5db1d7541a6248817320d141e683b8bfb17d204946185077a0ee048409d8d9ea0ef37bc0978d6ca0eb203c39b507396b62d7418050718cf62222837c4f7082541b615b8ef2a0d712142555069822e419e00d807ea0cb19bc36750638d061662830cf550ba13ca67948290a0bf269c4cc86e113554176102840684f309e4180505989fe106282bc31f20b6041a824c113080d40ee36182810ba140e6328804908a10cf615b8397067940c62458fe286bf09f42c5835ea05b0834203502ba05604e4091813d17dd40ae815814502622f8a815cc01025a35ca812c88b11021b84443500f8efa0a427fac2b706793f5613e858b0421113e328844e9f9319f43418e149f8b0e941474fa98b1e188a7d1c209080d3cd60d682149de33f747ea4d3d9a7a09f4767c58b04251e163d187849d8f10743114ec58c1e1aa269ec25104fa162c7d14cd38d823fd2660c031015e034a5a8c085003604723f0c27d0b163ea23afc7d10ebd1f0631d903487fb148c2cb435f810a174400e87e080df01bc1fe8e911d8a2d4469e8e8d0cf63a54284835f0f8230b21afc67b1d2a142433b82251d8e3304206840b1d263a3c2f786c10e42105c0c6835f004a0184202873d1f1e334a763c67b1d2a1424047900e9a7b2d4476283fd00de19dc8288cc108163d647474b519d8a0ff4748806f0cee0a145a88e8d0cf63a5469e8c2d1d8e3304206840b1d263a3c2f786c109fa1c8438e83211de13b1e82084fd1d1e102474985ef0116105269ec13b1bd52d461fe8b511d8a0ff46f5806f0cee0a148238e8f1d8e022c4c88d3d1d9e140c74a83d701e60eb4045810110913b3e04584091d2637ac14284170bde3a541eb83ad09d62202763c3fd1bd630b47c381c9826634f20e3c1c703920f9a762c3fd1d1537f60b98fc499a71c8481285d087fb01bc33b828507fa334c8188dfd205a1034205903b1d8e3b143418ecf1e6a3b32762cec51d863cd627e86c10bde1c8438e841706420254778c3d107220e3c26c84051f913b1e816840b207640ac0a28139025a37ec09f8dab1a9a380e0b08fc49bfb01bc669903107fa37f4701808b1d8e3b3c27e903b08123b342f784149d8f) (ReplayFast.packedGroup 6 0x3065a98b57057e0b0c060879b0c0e110420d48399cb238c440fc1ef005200fc3f5481b8b162056095880d9a7e1fd65aa8b5907ce0f9421d84331d1614ac77f854d009e0fbc3118407091e11323cfc493092a1e7a3f5c0f500ad1f5e23e84068fa7148c1f340ed81da015a3a0c67b0bbe1662315c06f185e3a5c0098fe5198600fc7788e990c5601cc0aa87408c5701bc617803500d63a6c3d580931cb2057c7f28cc3007e18ac3a287310e861da401481ef00ae3e1c1f38d3f0a4602fc0e247ab80de3cdc6174741a06236720e6c0cf0c82073418c82d68c5708e471840138026330c0378c2f010e1f5a0f9c0871e6d004e74e80131d36176c3158e5880273a74009862b1cb21d0412e8e9b0af2060c08787430e923dd47c787f30b32165c147828d0b7616f433d868103e51d063158e9b00de30bc0af8e588c5701bc3a0401380de30bc74d81831d2e004c12e810f0e861d247ba815f0bb615e42cc85970c561eaa0afc219043e01ac0198e30802701bc6178e9b1cb2004c04985d91d3e141c1e781a0821f00fc78c406f80de3a5c0af87d30a4e3a74087880d1985043e205810f1d31149e204840d1d3205a4661415f8a4e1cd474d87d300de057c74b45278fa6052c77b84f5198605742938d9c8fab420477f47d380de3a5c5aa8b59025e05046ce8d3f0f473ce4249849500721e7e84983e68eab152c1f9469584a6203a2a7c54307e5149e037812f1d2d07ce28b81f303de0e041d887a90f46149a2a0c04d04a60212087c161021d06ae0d580208a6310cc311452d8f3e207a1e5c5310a82188a0dbc43b019d057e09781411b3a34fc0af815b015e3ee45aa8b59045638c401b81ad036e00840288e8a836f00dc0db419d828234fc0b7c03907cd043e0978d9c80df3a6c087806f0bae067472c85df0bb63a7c74e83cb1986202c0b743cb8a0e2d545ac840b1d163a642a684850d8213542e684451eb21a5481a419d833a043c1e58cc302d23a6420487d51d390f2e0ce810f081614b474c419d80de043c74d83cb1cb2177c2ed8e9f1d3a3f7474c840b033912d60268f92879701bc2eb810f16aa2d643f58cc3081a102c74e8e8b1d3213ec2428fbd09ae1124776854d1eb22d3c3198fce80df043c1fd8e9b079601bc25a8cc302ba36740938d3f1f721cf47c18fee8a5b058427d84851b3a049c40a406f821e3a6c25a8cc30fd6396403790170cee043c02680851eb23a64204827d1d3912d61e5810f07f63a6c2058e9909f6121440d873d1f063ddc2cc410f9d362d545ac84b50bae043c2a7818f0a0e064474f85d90bbe3a7472c852d1986059c0b182731dda0ab2296ce9b096a153c2838e9f0bbe39642ec8e9d0a5a043c0a584f50e8641d47dc454f9d361f4c3aa87d31d36153c3e9810f096a175c74d8e9d0bb23a7c1e78b5516b23ee410c822b1c6207e4154839b04d2426c0b0815b06023cc432d86890da61c8a3e9c10f096a175c74d805f16aa1cd477b87f51d3a1f4c661815d10723bcc69e48398e6a3bdc3fa8e9d0fa6330c3eac08d04e61f5404048218a9a173a3fac5d716aa2d642ec85db1d3e39641e787f5198602340b381631dda09b415647f58e6a3bdc3e9c14b09eb00fc039410f896a3a6c08784f50a0e3a7c2ec85df1d3a153c72c47c1844a3ee227ac4f50eab396411287f489eb13d474e854f9f7214b610c822b1ffa38c227ac5d716aa2d642ec85db1d3e39641e7819f1f7208641158e31035a07e4154826b04d2054c69f81271b3a1ac42458119002e02dc296415381f603f4180410f896a3a6c39a8ef70f62043c2838e9f0bb2177c74e8e5909ea13ec74c84df16b220840aa8483097610fc745854d07ee00f4039410f896a3a6c08785db1d3a054c0cecf2f1985054e25a8e9b021e176c74e85df1d3e3f7474c873500be054c6ce86b1015e34fc015806d050a1ce439887351dee027c01f819d00ea03ac144805682a70a143aa8ef70a9e055403b82531f4d043e25a8e9b1cb2043c0a984f599860ed604682730105054e74d84b502a636742458fe3021d054e08787351dee175c5aa8b59007e01cc03a815504a63a6424284d71d16153422285cf1eb21f04255410f9cb21cd477b87390e621cfc2eb849900b2060c5a98b571d3a17642bc8e9f079e06840cf808d01d6330c012803f00e601d402b825304be07a4154822f1c6207c40878d9d09163e8c08c410f871205540a983b50f361f4c27a8839021e1eda407c03f00e912d61e58fb91e8e12d466183cb02ba36740938d3f02d23a64241814b00260a1439a87b1101e137c0c78507097a3a7c35a8e8b1d3a01347c8480f9d36017c5aa8b591e9215e474e827d101e3e9a7a4c73d1f06166433b8fe69e8f0f2c7dc84b51986004c1e58e9b1e8e3a74797c27d1e5d3d1e39e8f830932060c2bc85990b2e18ac7a387ab8fe63e3c147828d0b7a0e0418686dd0cbe0ec43d586869e8f094c797ce8b1223013404244b587963ee425a814b00260a1402f87351dee1d5403b825304ba3a747d38f2f1b3a24442a790289e5f017c1428fa70b164122488cb5516b2203e19e86750cd63fda25ac3cb096a1d0c83a87f580c200ac84c44b587963ee43fa8e9900263a6c39a84b50eaa24444074f09815e033a407ce9916b2203a488ce9d1d320a1402f8b5904a63e9c2a788219b3a1ac400d87e707e2))) (q (q (ReplayFast.packedGroup 6 0x8a46054465809e0fca22fc037019902b605680cc88b30bcc0298f9888a7114c232846b08be116450c446b942a11ac50f446588e219542328a12a22b152483f51138daa1452888c2250bb61662887c08b00c9443635a84bca21712440b084d6a213161410a510784a60202882c15d00fd440e16680cca203046c87fc01f042943f605790fb8666046a334c6d10d960b9c305865c83c300847cc81e10601199e3338669080d43e61938106a1ef0a040b380828e9f0e347fa46b9809a0202335c65f0d710e5631e866b1fea0b9c1ca874f05ad43d636e90f387020ec2878cf7f0d9943be2bf85aaa1db199436750eb812e01a2874c3e307ca155c873c01507e543962fb841096ab016c0aa848316aa01ca053c03b035a14ec05350e3805a08ac03050e19f0213541cf86cc8ee71dcc3c650b9a1723ce2156c5ed0559437e24284d6a1bb122c25550db880a12aa86cc03100d5435e21d8530a1ab122c08d44038806434e79184a09e9316bc2d486671e91433629a90548af714d42bd4583807614ec1f545818b06160421a90ad885e188a84dc09313211dc63b887e89d2f1b0426d4e8b804a165c77a80609bdb05a41da4d9d836e188a69fcef70ef530be7c7829096b312440c04b558e961eda009cc2f002637b45aa8b59006a34fc4c683e51f0e14ac29c84331d2e188c092909a9a7f3a2c0098c2f1e6e4334051804d006a01ac6f68d3f023e04dc6ce8e970916101c856817302da43461f283f1219f10bc22641cd806a07323e4c58b0f9143368548c2ea19700c47df417582ea01fa002c00500ad43262478fe6a18f123c2468794a18b0c5c0684cc19f061e620e6c0af1982073403550c3887e0fc2860c25d00ed3c662068f18a17f0c2c32250bd895a12ac31d86670c450e6633883990d9942ee0c090b9872e046a85bc21f1e0942d620e843ca137426c6ce50b3892a124c3ca4f0b806a3c2a84dc58f21353fb683f8feca16316ec3f98748a15f1214203851d1f5142b61048118a157053427a4f0b81123c2a854c035214f08cc03550a581ca1142782c5791e09428e2428f1e84f310243cb427584ea09e2850c425089d426e24a8406a13302bc08d508b816210a62228428a10338c4311504985ce05f2814c04900960c027f7c171211530be7f78e97002637b409d8c2ea03f40d478b50178ba2155c2ea4ffd8d8214527fcc7630e8d3fde02883009fbb102c7ee4fef985e004c6f68f87026634fa7f6c6231fcf163c2034fdd82a201ca7e7c211042a07741ca8282833b138c250401380263ef40ce4fbf848201aa7dec53513193df6126803300d50fd62a883f49ef3087403046378366148218dc63706353dde13482109ee7102c0aa80769ecb06c40104f4f8a860fda7a4c5810c453d1e06680cf0c860b5a220c64105b906766178013088206740098b5516b23a2c02683f31d3b152c72cc53507c610bc21a907f0c46160c20347c984fa085a3d7c7af0f91110661780130882067674b8535033938c624a833b0235330e205880e8d1b08d42d44441985e330c01280131d161104718868d1cb207bc01f8f870a6a34fc1f380151dfe3a7407a8f2f821e3bce7bc80568d1b1a340094e9988163a62346c5f9007e00945aa8b591f0e14d469f83e707c6005400c842f086a3bfc74e80f51de61d14398805703d215bc2a586230b061a342d3431b86361972779c40d101e094c2c2823504213a7e0ae80848793124c31142ad811a0ed4139827f02ce058c7c28eed07920ab274dc5a70d3e41fc2034e9982aa01ca69ec585046a01ba5abc21916a716142d44b4f847616a2297c3e707ca101c297853d1073107c247862290371a642d34815810e203612089888feb108c266844c85b30c5c16c47db87d60c5c32182d88faf14d420383f307e20f8c2d3854b083a19a47df47ab8a6a407c77f47958a663d923b3c7db0f2918ae03f8049060115f620e844c821f1034087457b8afe178c2d44527889203a2220c2bf0025106e29e85ad0c760faa161c63b0d550afe01d853f07cd01be2fc85350b51004e0378c2f00260afc74b87ab010e330c01a840b1d32103474e858b1e2e20546ce42bf802601bc6178b5516b20afc2938e9d0f56063c0438cc308163a642428f590956101c31d8589206a1aa420e86c109a90afe009806f185e3f94661840d08163a747788e98802701bc617801303e6330a12cc6750679057e18080e381be038c01040138026052c0378c2f0f56024c72c84f50e8a1cc43a18769007e096415f8e9b00b600d47e8815f1c6207bc014805707ce148c0e281c100221ebc2bb85791d3a1fd405f8d3e857f120423f8d9d02c23a6212cce9700de30bc01f80130296404c72c80730e8a1cc47e88e31005207bc02b8f8701ea34fa12ac67b0bbe16720abc0930466055c00c806282af08cc7f540bd8a9a0fba009c01300de30bc05e8fed198502f60378c2f006a3a6c0098f3700d6024c10c8e59007e162c7e88e31005207bc05e801107fe3a2c06081c10ece18b477b87e300ea165c12985d710410306291898c817b01bc6178f3701263a6c315803500d608647e880130b161f5c40d8d9d1e2e3a644068e591c6207bc014803f00b620e4397872d0ed21ebc77b857b0afa01d4039825904aa055c060800d017a06f2060c7690e9a00a406081c50a460fac21580f50185) (ReplayFast.packedGroup 6 0x1343eb42478bf6091c20a8c39013243d28cad1450026465420884a31e3d46562fb8012a17f41bc87a4259987201b40c1809d21ea13dc85f411382260962875c23321d51f3e0a8840b09ca11fc3e750f59bee04ec75350bf882213dc209860101352dbe2058072808f2dbc0238f371871011e87a80471d4e2dbc8038e9521d205046a4803908660f9c2ab8465217d43d620a8b6f812a026461c8e632322009401f80610e6a3bdc78c8eb30bd6104427f8ead0816203c129858b0b9e153474a4047808e3f5c61c4b6b812e04cc61c407789ee1042023cf871a9200ac5b58b6f0306464c2eb86010bee17ac7318eb11d6609748c8914b0af2103439e87351f063e3c3f98ef722220c3414788131e3201dc87a837f008d464e282841088971074225427988fe09e2891c5f30829425e8918ea716e22db40a0812f1a92369c01c83e507ce18fc2199035080e125484b512380be06d42c8828504a208ac01681ef1f721cf43b791230a4641546a485eb026610442828df6a24707040d28fe30b16122c244912304214646112821d1d620afc71c518f815e04520d5c051035546362848095082d462e3688f5507260dd28c4c5cb080d461e3308686a30b18c41635183824e04ac6295079a05641e27a5c79d1e9507d60eb81f4a30318bc16347118e220c84786432d8f3a0cb28bfc39d0da11aee36e865f0d75011e02387a88b7b10342de517d89f6067a8adc69d0959206633186ba808f011402387528e4f1cc402b47078d4a16aa362c3210e0e20620b5c6c502d613622dfc5bf0e4e12e23e7d15b09751d2e3a587ce9a7f01dc69f828e861b0a34186828e9ef300b47bc50fb891643ea8bdc6a30c4545d624291749f5b122c7d64275860209d4197820ea2f307bc10e8290a2ef0ccc08a40438082010a165c04d004107ee16581fb039d45d627b84d8a2e7023c209517181ee015a8b7c10f04ba45b288dc40b223545b669f828ca2d708f403447eb83de1faa8b4c03122cf08f40355165812a01928b1c0951321441e01e9106a2c30c8c0ff42d586320b528afc58b0ba916f62de8074a2bb09cc04486b88b7b1d243f985bca2b71f3c3a58072a2b3083c8abc01f02351dde1be8776a2ab150c1f75153823a007c10751518166056c08b514f862e0b528a6c24b0b0a1d82857c085031e0202164c30b0591151e15883850f35145e0ec85170a8d3f361b686ac9f6f0ccc1094e9d8822131c05e4abb8bee105211dc23b1e691d860d68333042914be33b8594896f14bc25b8d5b1ef6023c63b840b1ac612146a9850515762af43b0801507e60fc420384451cb3147c85e47618a5e12dc6ad8f7b0ec21ce4398808f18ee02545ef8025007e026469c850508220f9c7e6805708f211d42b18565132d1d866ad84b7011e31dc2058d63012a2f7c01280991a7214bc03082251f6d12de6ad852f215e13dc6b1840b1aa631dc02683f1096e103c40180e5089a10bc87444b79ab614bc85784f71ac6354c2058c77009a0fcc2818d6715762af420a80911a7212dc2ef8e9d1ac912de6ad852f215e140c6b38d1909ee358c2058c771aa610540488d39075a022c5ef8025009a0fc43d683f301ee040426f8abb157a24bc25b81870a961d8472c90751aca452e1128060a15f452c5ef80351ab614bc55d8abd082626341f2808b0c7e10bc63b840b215e358a8a5cd190a5e2aec55e81211a0e43c62458407095610bc2c690bc9f6f428c6b249218cda43c2297cd530a5e358c2058c77009a356c7db892117be022c40183f1229310748a3c0e5089924862978d63081631dc6b089211ab53ede2978d631f6e35828a2c53507c53ede1f2840b18ee356c01a8bdf124304ec0978d191a0e023c0ae88028a5f3584297892107ca356c7db84ff1a3204ec01a8bde9f6f359401a8fb7007634aa8a1c09908313ede5ef802304563edc6ad49218a5e35946b08d5b12420fc4222843d0c7e0f9c4c6802300762f7c695822b22863ede20885d71f6e19ec3b28d66a287356c27f813b1a3124866ad81090a5e35946b0801507ce18fc21e844507de155c2ac841109fe13f468c81011ace276407b867b1242118449851418c7610f2297cd5b15762af42c284070a5e00541f884c121c944fe0b488029f9b07bc7e68d2aa27b0efc154469b8d3616ba1fac05107e93fde0278ff6a27705cc08e49e18582278289cc6010ae944de09f81331be544d601a83ea8087010c3c95133835a0752898c04d07e144be17b82e7020d44b614e83d6a237055427a49d9894e18ec35349b3873e1b421a5c35306ae0d2c4ec49ad935a0d0c1a389ae935b26b41a789b2a22f0adc15a911a943f445c50f512b844e309a894d06d0ba138a60658e28a24f00d41f25125a0da1752891c21504f63fd2890c4370072034a88fc27704f60c0288ec69d0961446e1e3869d06e5446629585490c6d445e11282268a5314a483f50bf889a0fba714c64305b511ae2358c1c9c4308b41158e20844f42fc72f82271c5142fe110821d1c6d287e50c8c35103b086c60b4071807e01c2335c65f0cd61a1c3dd881c923f42fc50f891908e6247a50fc47908ea287a85fc45b08c2118c4924a19844a087c1118c0c91af237446c859311ad285631490be8ff320243fc48118f3a2042463c477118d284e20286558c9e19342e64471880a01ac00c821488d7)) (q (ReplayFast.packedGroup 6 0x193c3258572a46b0ad415c81cea46705cc03f5229846248a28abc3331f6e083c2029156a463147c203522f9e1a197431a84aea45b04ec915c1331a4947c615a91f0a04b17fc8125229a1fa10147db5025878a0aa2155c5ff078a0aaa447c6b3204a1b8c374888ea39b1824309864d2399489e15b82b9042d48960a2812d1b65488e33e91d0a44302341368640a43f153405e84650b9a38e422686190d9d487633d91d0a43708c41544feb84623faa90cc6190d4d485e35a85bca42b152c7ca52138af217642ca52118a0a12b22e9c64d0ba5483e642812718dd483615a82b706dd482e20084a0854f08c4153520989ce1ad42ec8a28a3a317648e8520788563c22391c64b0c9a1c8a902c16106663eea8ffc1a301b60682810c603204109c62ff854d23fe11941388eeca0430264810520384a60aa28ffc5ff23fd480687a811ca3ff153477f857308ca014432d830104e309c436185d290c7153443151fd8a06413a1afc5fd06bd191e32386490b7147ee28187649f53085c4a78fa8a3cb479422651f9825a04846f951f79fde24420d7c1af00413ac62ef8eb0a3eb122c08e45b38b6612e2795cf2b229547ce2c78210a3d705748f551f1862a0c028f7c2b705723f1a8f1d1e31f8147b60b48084a3d71d8419991e9880a04628f3c5790b75479620e80cea3c700540439104a3c301fc00d80cd062a066a26dc6510c9a136a8efc2230d0616728eec08704fa1902892c15d1f593f6e13e81ad224a3f6a25ac16909691c1638287cc8f1b057435847798ef21e328edc57904f1476619a8622a3af221444c86d187261b42892c237224a3f1a8eac14f090612f28e9ce372036361a8e8c5790b313e7601982391f39473e27c84a8a39b1abc38f51cb8c9a193c8afc27d22bd472635985d483a70ad415c81d2a38f0bd40be4fc584463f122a0c14b0a81414e11b9052a0c7088c83151c58492004a833c17320ce04728dcc5df075a46e412a51c38f6616e28e0c76f0d571cc435551bfa37216728dec0b3060146ee06d80b30d61079e0d881e68a5b14b41c0400b8c5a002c0e051b9a3720a4280dc23d08e30ccc238901b00d546e67ba877ca36f1a2c38f51b5891604628c8c05d232146ce1998374a36342f420351af8a46086478251ad866605f28d5c3ad052146a63d9877aa34f1ecc3ef5077891642627a9c139027e34423e3c7c71ea604cc0a08d729ea71f1c7a98d02a057017c8159076a34b04e40a28e0482eb01240ba51a387860de21fbc64f0ca201341fb51a182ba04628ced19d028a467e0a08d0ca33b37bc09f8d12a33737d40a28e12a3330f0c1e780468d1b16143465197848a1c1a8cac5a7080a12a28c8c4830f2d462e240847f1b6944ce15d82b7023544766e8812f1ad144662c285a6a207122c87e50f5892a0f221b3c1d506ce16b285fc01f0229425e0ae8da6a0fb10142d65053806e0b44899464182d2020a16bc64105ad18ae7c2862aa06f194407283009c43102483e4b5588162d524d6cf5d23150d2e1a589ac839b073489a48138bb6204a159c029056505ae280816a8d770894710445985e21162293c04f0a4d14661ef851887030e0435d4819870e2062164c62905911d8611b8760872b163488c422f8a0e4472053c22f014d0d9e1b383948477161411d4f958b1a18da714c3191c51227e06e88168fcf19443f3489d913a222c377889e9ebf122c78f4f2781b60602759c48b09593ac61d6828e871f0e3c1414ead8bb616ea753c47f0975056e0578331078643f41998231080a463c10a836f0426056c00e8019059a07820d5c03703553a560a58da69cc709bc7db4e399ebe17326fbc1532205369e057917688bf121427d84aa83570b440d5815308bd352601a806a999b180420a4c398a061042159c2b3055e3e525b8c48b095d2db60b08fc296d708c4197826b041d1a56193865c8b57102c34a40c5818a008219ec4a5080d091e01f8fdc808f004c0238035048e3c447314247808e00d484f898d07ca38e429185390a560cf475982471d6200a40f785ab043e2dc45b684070b1e188c2198d4901ea3c143f187310c5a1aae02b8007038116ae2bc821f16e22db423e841f0c46123c24a8f051d5a369c3f18f830812017431687990022070219ec047006a0f944c6852b0a722dc45b685eb082a104404a8df704b23a9c7f1841f0c4612540928da684b310bc2519036808f091c7588c390026011c12c8e630bb63acc84b86aa84b3004c2d58c39013237dc87a8f8716d63522023c0130b56465c61c8025048e3ac42d58013008e0964731914b0e7a3e0c1128e950136013484f880b1c72094475981ef1e5a3c141298523010a3bf48648173067a083a12cc099012237dc12c8ccc808f30e41238eb1008e08ac35540479d5a3c9c666803f002630e401280610e6a3bdc7ee80471bed3c9e61c8025048e3ac400985ab0122398c8a5873d1f06089474a804d07e2427c4058e391d6607bc7968f0504a6148c042914907c516ae2d5801290c7162c2f68f268b5716ac74a46aba13e38e22d5cc39048e105430090e91cc616ac8c8855f0aae414c71c825103de218a2d5c3ef08ca10742269007217d16a629a83e6848f3a540099195048e17dc2c285a90b5614f433386aa848f17dc1208415048e465e04780471999091e8ca82470b0a10545b88b6d0136) (ReplayFast.packedGroup 6 0x15e46608f048c3b187497c4b5f8b9a38e4832461d8c3a3aac7898e8f186602546f8861d1d56350c7508b6116be449c4c68fe3083e424c09284951b4118767478c330c3a42dc754821f1c6a1f7c3f48ef70f0a4bbc02385fd082a022c0878cc6a5df3a3c6198f371d1e30cc30e8095011637c4663825d1d6142de7478fbd186538d630e909f006a263471a85a90a4642dc7544e8f9d1e187497781ef25f3427c71a52efa5de3aac97bceff0a9a4bd600a92e907c94bbe9778ea90c3a427c71a8f790e6a3bdc39e8f8f1f0608742ed8f05021e0a342918cc704a60f8c898914912214bbe5b08b5f0bee1f5e2d480150b0a1f5a827c509209d44461d680469cbb15e4888461d9cba333472c8df1012e30cc6a1813b1d41183630e860d08794aee11585d90af24aea72cc0991999350e9778df125ee39646d08f871a86025497a52f79f0e350c72c8da11e6e4bd60938c32a5e73e442c5827d003a101c04181131f8d430620690c0a5df3e1c97752f180720f92977ce591b42047c6a14e599cb23a3a867c015009e433c1f24e5996be2d8472c8ec4a5db006c02683970d6142b602780b307e203943584ec58916101c973850325d619cc8568017002a1ac41f88f1f01ca15f42268ec5095d42b61f383e50c7e147485652eb8916046408d80170036037c86852e987de11942be52e7880e12b42558413082218ec333842f0b02188c354851f0a3a180c95992e5931a026a72cc48b16c22d7c28284ab22a210bc2268e8f080e39641f744c9899215f2731c2311cc5286e489847914354b8e6a881411d813cd611b8f3493fb283c23089fca5c3318461585db18c54b7e0168060a5bb172435dc39d0d99089e35d8226a5b7188422752d9a5a63cf496bd2d325ad4b5696c8f3d25a64b5296cc6df0dce1b6450652d78de628da969c6f90dc64b4a96ac6df0dae2822969c6ef14694b4636b86e1140547861798621089945b68b680748c5701fc041801503c6054c8f0862aa59f024420b5289892a4a22966c52322694b2e03a874b09714b2611e8d48a58f179420852c58b02101a961c5790bb6418a960c17309b14ade00a83e4a4d7148c9354ed19da23ffa89fc411256e1742891c0972245431e047913ea16b13442e8478fa18e101a3adc6352169051e16381470eb61e3a164c0bf05914afe95f92c114021b9c51652c18dca1bf450752bf8df21bdc36f8a0497d330c45ea812b17d14af636b8888a57719ec7cb52b981020e6c03f432b8cc60caa95bc4c3080d074629f803b03a1109621280e101712dbe01f8b6ea56b18d432e41f9807607e480152b3809a0fca958c2b70576057408a52a989220adc15d92a8a55f021c4c852ad83de3cb2165c2b905760b2a955c57f1ffd4a9617882ef25494aa60b0811ca54f161491351ef84a647ba952c5850506489a951c03b03a94a8615c82b70f914a7e9468ac2959714d42d34aab856e04ec099812116b62aac83b8acaa53b0864884529b847e442615c82b722114a661a78964a52f08e443ec2f105de0ae415b820f042a162c1414879856e0ad443c887d06922222596c1ef165947d601a8f9894830adc15d91f4805f00bc520513385ca0bcc15a82bb00624a3a5acc2ef05e60adc15d811516b244ca94ac2b9056e08d4884529384a63f1a801c2b9056a400a948c141024e2be49468abea0cf124483351878c5e461a947c10701994a362459132a517033c18c80d2a4f3044c4885269a4d23052930d26124f24a2c7c38c47024a49d45f6528b8026498493c8f87027a311a944c0af066e046a93ec4f324f9498693c8f8724c249d4943c13900254a0e9418802a50b08b4911528385322442297c4af0a5e0f8a940c4e909de3b4a93cd27917b2496c7a9812124ee340293cc133026e04d408f8c4724f2004a93fc52b0a7242b293ec4ef1db149ee76c84e51dbd49e65f6927784da14ce11891588a5314cc294527584da48a2939c0390a6a17e41f584330d1949c62159126a4df05cc042526d892205cc26b452f8a4614ba34dc5ff0a6a1a6a8e7c485239d49ae21583e29ff70ccc7fd820e90df08c41554519892205cc08b42d590de0b5442341a983521462909c67b2425456624591588ee31dc42cb4a418582070a51fca41147e0c02934c6b51835493e0938d9ea48f04ec9234f47824236fa06dc0db1e8d0a9e13682a6a49b49340a0924e9ec32eac5d683009a07183c7b04cfd99fa04b40a28d02a4cf04840998d04a4cb2c0c5828300a4c704cc09d81391a814986090813b1b65497e7a88370a4bb1a74759517b8d2245ea278c4f11da5495e92b8133024233fa92dc13324b304ec6aa52579ade49560938d0ea3f308c41084da3a3f2368c09c8d76a4a72d6408d5137a26e345c09c8d449d473a8c09c81451c213a8e6f9813b1d454946199836ea2b30ccc8ac524f827e3a8a926cd45028a357a3c1c48b06660dd408d86910d46007c05b878304293d2628291428d1b09142d786a11e9117ee2fd868ca497053c6424a8195022a0c311469b848a1a6a924c405095d41ae27b906aa48f04846de5245815e0332921ce11025e35da6cec1b301b63672920c49121f9098e3ba8262a47f1a942d6523d8cee0dd28cbc5f90b0a465a91dc6b513494436206848302aa44324cac99513361b9c4be52398d6a12e21cbc39703013d4e7a98012a46f)))) (q (q (q (ReplayFast.packedGroup 6 0x17a45cc85ed1672175c2f1887f05720ad454291ef007e0fe403a916d0e9207a40f78f8f16360a3c01983a7238a073a1fcc5eb0bda2ce48f78a850bd22e642eb85e310fe2e441fc8f5b0f86400c3a48b871eca01c2801c67b09da49c42504f658296102c5c682b7236a12147bf8ad11fc2053427d8af09eb70fec15b82b51f063e3c2cc828f0cee19f41d08f5786e6004a43fcb912542027c59c8a5517322a147dc803f0e7a1cd47c18f8f1dee21fc1fd840b0e822e345c391ef1d620a3c0388af10742052c27d81a090ff0ae415b929300e921ee6a28a78868321ec1a0887e9e8b3bfc00a80bd0b120f941f3841d21253cf626690649d9f1f1c7678bef17b6047c6004f3b8cde3c6a799c5df1ce130ae615867b184d185630a843c852f0a5c1094ecf9d9e3d5c5e74ecf826e04945e64ec5a48e490a6decd5f230636f20f1cf650362078c10743c9a1324a241e44e81a4b23442730c4ed09c2317272dc55107e5395e00f82168953122c2544ddb8026050c0988d0099fb0d3437680469903180c9674be9824a32023c8c79117d233f40a0924e97d31e445f44d8b9dda15d2696c64b0c9a1c72659cb3302f11e466598791179a04c45ed479182521e42659c13f19f9307636b899a9667494c08a40c9809601fa062c0c901891a16331821f0d0a2046408832a8f9f0f2c79b80130f9e376c1e58b331ef6396a599cc1d166605046964b33802600e459983cb07ca0f9c20a855725d2395a599c0130f9e376c1e590068f9f1f3c60e8b331d9e396a2e5c40509ba3e042e5839d09fa1b32599c7cf027630723e7cf370797004c3e78c1d1d02396c09d83ca8f8b13f43b243cb9d8a34b401c85a91d02396c7628d2d1bb61f3c60e84c1025e362c701861d09c211fc0478cb3081600e401f802516662cc41f283e7085610ec21985231e12011c33d84a10f861ef43e28f831dee1cfc909807500c23984129821907963a42784c5090ec93b163e78c1d1d02050472d47cf8026395c04a8ddb011632cc4c691271d02396c5998b311d8a10cc84990c90c3a1f3c21f812507e2362c00d8e309d8b376c7408e5b026e34b2744c67b0bb224b2740c0131e12307404a8ddb16662cc47448e571f0e3b147408d2c9e13004c02f8f09013614145998b311f0e34b409390f11b153c26009808f1bb63b3e7c381331a591f3e01f87ce9d13395c27b8183090a2ccc59892e69d03047c6c54e79812a3cca6f4ce3921d936661378ece9a7718048a14b4d8cda1b2a0e2c803207201fa0dfc02900ad000e0e28003037d2d2e0188f1093d3269c36f89aa936310ec89a43ed93d20d0450143b7876e1912073c7e700420fb40738450935f0bd417381fe86bb00e41f283e708660d7228fce790a3e37a45a58d9913623a0409d813d135e30aa5a5c9b10a3e37a40928e808a3f26c4740851f1a76458c615803907ca2d2c0978d989697147c69d843300720f9c5a58b4d015e38c48494e6f811e44123cac0390f2a0f9a716c0390b510e5e7e59077215a0e5a4d8c51f1f0e34ea3cec79d0655147e4d88f091d0239e428f8fd71855147e7848e811e7610bc4d88e790a0a2d2c5a68e2d024e39bc6cc848b22a2101c619844d0a3e0fba716c9b11cf23c247408f3b004e2d2c5a6848500ee101c2eb85770b023a2484f8e2d04563e5c33b92109e7726c473c8f091d02141489390dd1856049c6cc4f099cf226c40a08c2b13c700d48b249b193c600d40328e791bd226c409b8e809363278c4d88de9006a047c6cc80771cde42b497592ed21a1278e61581331bd126c62078de916962d340998c2b224e263421784350a56424c83f866709591c9e3938738935f406c0234281850202123fcc4950926424a210c421083e046a1aed0c921250d5e00e8f551f8d0d4e1a987f906ba0d5c4f147f986a626e41ad89ae86a70d4c1aa834f13610ede3fc85e087670ad418b830085bf0edc16f83b29d5f1b9c517417f8c5205fc50a4eab9eb62852754ce5f1e7a4b4c5054ea185d20bec0834e91898228641138c1c9cc7013435c91ed0149350609d81331a81397e35992d49c6f1b8c9684df38692461a0f3c27703cd204e20688129be302bc85c4aab82722aaa6d1c1332521351601d900286570e1c1954cc9891a422a61ac58b1cc5132607284c881c3038485045bf881216fa619c40521792d96336840696c71d0c83a8f788983004c6198e5f16c62d944c68c351be63a4484f8e3703de00a46608cc9007e015c39887451fba3c6430e8eaf1fc6411426080bc9983022c9598557082930d65b1803522ca004a5b2cb63002603dc07a8cc11be52d8e84f8df10a4630d46d18c331cbe2d945b18e3704a207bc75080f51a8a00e43b581a507ca10cc849858f080e19d410a4ea19866397c71b8df10a4630d46d18e8f83de00947bc876b0e72001c3934e3589fe026a6f8cc3507c637c421a843b249937c65b28b6307ce005401c8e9107e20fcc20e854b1fda10f26d1cc33213e089a660d1631a8930ce7488013199a004c6198097186a33047514da18866424a660c0131982350e27b8cc78c021042660cc3300262d945b18cc1012e30d46d18ec51d453306666801298673964009418b891600e421b8fcb1e76062c78443cba06a3d12089c57908123ab2058c0b10795019e120858500ce101c00c81130429187630e801296c3) (ReplayFast.packedGroup 6 0x19dc7c7857900b20bc417282b7056a1f0439a8387174605140238371046e0d040ff882310ca21b414882790a5a0caa1c3c4f707f1092617282ef07b2186c366861f05e209241d6813b111621c424d873d1f1e3ac412992270d7215dc2aa838707550926177861b0d9a09221fec2e505de053c1ec80ff039e186c36681d30bae0ff42698249960e092439e8fb884930b9417783d90c220bc415b82b51f063e3c72e92850cee2ba41b8823715ba07fc32e824889a70bc417782e505720bcc15b83ad0276126c39e8f831f1e3ac41299227041e15dc20283ab0b324a1433b917909a608dc256907289a712b4591449b82424b7c555920d046e4a7c59143fd9616073c5d8857900e2175c0128f970cee2e0c89891e1207a04ec5d1414f80e205fc0a7917300e205fc27f83f9a3c244c45c1414f80e205fc07f81cf03a6053c27f850523c244c43e0873d1f062ddc90e8b7e829f01c48b9817e81ff073c177861b0d9a0dec0bf85d714ce29ac07f8253029e0fe4209857909fe14145308a5b1c42469c90e43f986f60bbc30d81cf0d9a29ac07f814f14ce074c0bf861105ca0f6452183ad07f241bc32e8a6123c21ad44fe43f994d60eb430d861114b61a9c838414f84a6073c533857903a605fc03885d7081e01ec0478a431d62053c3be877b1eea1ecc3a08e2114b6121453040ff86f629ac0e78a6705de186c36681d302fe01c430882e505720bcc15b9227041e10141fc840f011e0f6452183ad029e01e47cc8a51256615742af8f4103de291c11b8037149e1aa407f8a3d0cfa03c4486414f85e20bbc17282f3056e0aec08e84d9147e29840a786b509d6255a1fcc6b914a10e1e2db888286f705fc8258070868307bc59741d3839e05fc038834103a6412c5254341968e15e41a041d383a605fc2eb85f71d162d0a1a0c5f71685074e29183e700722a9c0a08b3d251a049c563407182fe073c30d82f105de0ae415b82bb050601c45a38a7b081a00fc0e980c114963ee439a8ef700e6052c10b8405023a2b1c855911b15ca2cfc27f84d90bfa1b320e9c0710bae29ec0e98b43039e2d1c2bc8e8b149610340bf887d047a2cc42fe851f0cfa16743ef8ef7068229ec17782f3056e0aec04a8ae5166642ac56341d3839e4a92038c07103a50c2e7dc8ef51e0901c618582ef039e05fc2eb861b0aba17f42fb86cd00e22a64548837b152a15e451c80251f723e5c39e8f8f10f609260f791790dba1bbc4d4407185de073c0bf85fd0bee0c2c17882830bae0b9417980711ec22ec41248a6705e20bbc14182b9056e21f410b8577070e0eaa124c5571319074e0bf85fd049101c601f825d068601c414781ef03a50926185817f039e175c30882e504922a542fb8a910af20dec51c802500c21cf47c185970a4619742b8437b95222a6430d861105de0b9443e9297047a29e41e986a914fe07bc1fc424985de186c0e7830b05e20a0c2eb861105ca0ae417982b70492097443e92a7042e3d845d88577070e0eac53392970935092618582f105de073c141817f0bae17dc038828f051a07bc1bd81d3821e1d0c3a490751eea1fcc7dc81d3165e2ca452383ad243a204c56e8b230dd2141404a887683a709242bc881309a629ac1fe81d289a71b748e84249975e298c1d380330982092491a449b847a2cb41e986a916ce19f44c143ab804a3e5c030867d0e7a2d9c7c78237165a0a421c3c2b7056a0e841d38b67047a299c0128f970cee0dca1bdd09f165901c601f82ef0c361b3417882e505e61df43bd8f751dee043c03880751ec22ec40a583fb08161d045d49175173d0c2e84f830a86870974206916c86170bc417281fe82ff05fc2af830b1672073c5ca817f03d2175c8b78a8486174acc5b9417f967205fc0f78d45163505fe59c88790daa073c2eb82b7056a2e547ad8b910af20c2c1d0838702fe060c1a18013222e0dcc5c387030e1a16643ef83ab060a0dec4bc89751d5643ca1bdc30506f60ec43d487a510123db450a882d105e26a413c881887570adc15a8829105625944b5896f04f20c448798f6f10310d0e15b82b506864a620bfc30b15e20e9400983ab074221e436a82b7056a0dcc34e87130e1a2e1c2778969132e04dc0bf438786160e8415b82b50cee21fc7ab432d89a6247a185c879056e0ad47a18013065a19dc185871906e50c2e19680130daa184431082b7056a0e1c4b38971130219841858a1502fe201440380bb0f7637cc24c879d130a1c244be849b087a25ea1c3c6d5056e0ad41e3870b0e362bc41c3896512d225ac4b786610c4e197a1c3c2b70c5e0e1c4ba89971352198432fc49f10221a1a1c3c62f061628540bf88070f760e1c4bc89730cbe127c3434387826e37ca196c0130daa0adc15a8f6520060f1c385871515e226ac4bb896d134e198c1c3830b142a05fc402811f0659400e7b280130daa0adc15a896712e2260c4c0869d0e060c2c50a8b87130a05fc402812b0cc60e1c1964f658e321c344c14f4390f23d9415b82b51e860adc15a871512ee0d1c4b64f65856e0ad41ad834d12c93d6e2fa887890ff0adc15a834506a2259243cc1cf0c0a2e6459c82ef05ca0adc15a929b22120f4c00985a3074e259c4b8834913050d0628f861b0c220bbc17282b7056a0f4c3548b310cfa0d0443c43f98cfa0e9c4c141d38066074a0e7d2a10bd6)) (q (ReplayFast.packedGroup 6 0x3a3a290c40520fe152c290801d07e520265168a2f0dde28122f3c5e721dd201e17582e70301201640289b90dae26da402c6e30dba27223f8c9cd13761bbc4e542399b1e08746c141d5847206b40ea8f9c833b11fc33d819c8faf26bc84247bb848635223dbc6671fa5133e26791468f6b10bc1f1479d8722060203ec08d0f1a057400d807c8e3312148ad43418c020d02386c2251e0a1f7c3f48ef70e7e3c64000914a8d2b087c3e746878ff23ce2331c21f0cc307bc24d453f87ca10742ad83ee88f7435c1f243fd83a230141b3c2191a91074611281d1043a427c6ea42d98b1e0cd479a41d18a6a074211dc48d080d074610c85850b5a08ec10e82190442074416c86a11ba22b8488485850282342488e8333042a06cc1e4423b8432087411082d9229a08ea16cc2bf1b9507462c285ad247e1a7c6e5803b20aa06b40e881d585b2075204bc36707fa025c6b5909f1ad2087c23d436787fa086404b8d6b17c608741128d691aee08ee2c2823b035a14fc01d83668cbf4ae40be4653835a039a30fc7351ef1154e04d841480a301442a983f287fb0ff484f8d688c3718ec2e7c41f08790ff61fe8d771ae235bc2fb8ac1157e1f5a23dcfbd1aed0ff604b8d6b07fa2f8c0f78d71131a449c04b8d6b08f635bc6608c7b093635e42dfc54d25d114b623f82550cf6138c269d0d30fc911ee6b7898d012e35ac5608abf198231ec23d8d790937176c8b7447b8bd63d142a68e9d0b990ff61fe8d79012e017c6b88f130136202c6b743fd812e35ac7dc87350e7a3e3c7c181ef0bb6397478291791e5a148c1298d711dee025c6b5810f18f60f9c1f18015010a35bc89892b3099210443b2855f0aba35ec37a86ef132d0fe633785d087570f1438f40979ae2025c6b74259886a096204bc601213e35a469e8d77012e2f8c115834118f63ee439c87b50e6200fc20884df075635e41fc852307ce0f8c00a803908560fc467b843f01ea06fc23d81e90ca644e21fcc40d213e35a469e8d7704563ee439a8ef7101e094c39e8f8300b615e4745859b0bb235ec28184fd1ae635d434182791ada00441188f1520490eae5608abf04e215347a280bd0b9a38e42e78f3d231106be0d78622870f0e4c832415f8736057a1bdc6350d290ae621592cc812f025c20a42498bb224ba0bfc579081a1eda07fc0ff00e2008c19580ff00e205fc02982f304920b94083837b02760bcc172810705de060415a82bb1b460ae455b8a4102422a7a1bdc2f305de06041bd8af91f0e29045508127157d0dee15a82bb02822a8415cc03901990926011807704922be45ac812f157d0a6637986ef1255092609d812116b22b5a0bfc023068103fe03880ff00a6017c124817e83f30adc15d8491227503fe038829900a60ae454281f901fe34f45c840ffa5522e34205802500be0adc15d80ff00c21cd477b880f16de052c129811d080a489a15cc2b900e10dc63608faa85732b4415c8053025e2e1a15cc053056a0aec890812715610a660298af116b20484568405380a6295401182f105de0b941798341057201dc7c38a3d0532026452181811482047c51f434181221052195c09908290ae60298a55004610540298a5505720f9401c8a3d14b6026409b8a428573014c52a86110c420a6404c843d05ca0bcc15a82bb00724a3a14cc05314aa008c20a40539e160a648fa82f105e6014a14cc0350596404c7888af116b22b4408f913315610a56047841480e301c484f8b0e80e301c459c414f9cbe4b64508407180e208640118b35029e478489880bd07e22d1c00a8415082216a41f38b430a460a5404a823d15ca2d645988123158d0a562bc8a4b01363a2c28485d90a3d053e59a82f1036a0b940ff80230c36184417282f3082201dc27e84ff167a147c32e8ae5020e15d42b980f70a6a15345a186a71d122d1a038cb3900460ae415b82bb10fa083c10a8405052a292c20a808f00f62b9408e8121158d008e011821900e20d0414c8b4306e20cac587822b1496053c43e4371868201c459c4341804608648848341065601c4011821906e2087c523887d1636053e0118219029d0dc61a08071004608645c8829514c50d061958023044a087494e8b288657008c10c82b9056a35142b292a285334a74011429590fa053e045898880e3180494a802304320ae415b814f00e22e4401180ff963608ac52a40718046086415c82b701fd008e011860100e20a540bf8b73006a0b2a14ac02300e21804124c2950492004a14ac2b505763c2c52a813f028a2ac48908b8684930f0c118920c839f13ec0b48fe082ff498457840ff8076073a038c0ff0046175c0bf8071150a29542068025252a09245c882310af23e5c009867d0bfe2e62124c2b9056e083c12981d38fe23ee20e7d235052a083a0bfc0230466008c15c82b7029f262414c820e81ff073c5ca80718c02008e0bf85f702fe01c40e785d701fe2eac01185fd175e2dec047804d218e1ae47378ba704a63dec959913115b2120c35a8b9b0a8610fc27185be804703fc5bd81d306f603fc53182ef05e60bc4172926500e205fc2eb82cb004617f45d783ad00c20ae415b873d1f1e0a3c129820f22f22ca411b8aaa81ff03fc2fe817e81ff074c038817f039e175c30d82ef05ca1b3407f814f07b20ff4207824917622c2c195873d0276126a195cf831cba) (ReplayFast.packedGroup 6 0x942184d20b0e81064e0c99018859346741588bcf02863002162cbd3026e308a158c2b11a82255c61842b1a33a2fea0dcc4912581035606a837f0f2502fe31781b9058a1dcc05f42a58b4a42420fac37d075d06ee18a836b07a102fe14381f481430c2405f80a107820ac4385866f03764b7416482a5047a027a184c3930e160ac433785eb0d990b261c9864d00460b1e814808485633dfc1c9870b16ca1b32157c4ad02110a8e1849180814302fc11e870b01420e1c7bf86d081430a941c9870b021a0f6419080a1028e1334207891e828f248420340a1854a1c2c0dd80bf0142051c2e48fde83770a8c0c68393054a1c2c1ec82eb017e0d840dd86cf09a23dfa0ddc5c90cde1b1c0dd42a387261c2c06bc0d70d9906ee0be811b003e3f1a0c2c66f080d051e11f8604821b064c78340bf817e035e3378b64817f0a941c9870b12ca0a8c8968193031a19c40cc86c5115a0a941c9870b12ca0a8c8968193031a19c496e86cd0d9e0f4c18181990d8a02fc06b859f021a241423a89f4821b043423c88ec821b11e447f8383120d035e2d8810d01ae24fc4a58949114a15140dd87d90f120b2206bc1d90c9216c406b89f913ba24144e98545055e03540a340d781ae276c23b88ec81af076432485b1055e035c06a847713e227442a2814787121d9a06bc1d90c9216c448088e10a8a0e247bf87dd099a1e6c06b88fc821b22ec4b9847712e902fe15283930e162594151912d0326063496e86cd0b8e16c436784b307a60c0c0cc81830d8a19343598023074202fc0a382b10b4204347bf8f951e750436367867125ba1b342d18f59030616c405f85c31f76085c00c85a103b216c4259801f019a3dfc2668185058e0432158c3a1054a1acc385839312ca1b14151912d030606640c983d306064b7436686cf0966063433885c70b6202fc158814687071bb41ad8046821b043447a42b183b2170c2d88fbb09660e4c38583d30606060c36289650c9a008c10b894f1fc6007c00c8ef1099a3cec0668185058e043447888f308ba23e2086c3850562192408642c7870a0ac432482c7021b035408642c7870a0ac432482c701ae0436171875f021a0562163c919123618fc24e890e830b076432485450fba151c06a80d711e215143ec87890c61051e0c281470a4615c20c2c8b912d606144b041478432175c1a380470f9e0a443c082c70f72265c4658701021a127c0a342c7858e230c4b1818583b60612163c2190bae011c3e786ed05221df47ba859d0982168c2d0899c817f02fc49c893708ee228205fc8c711ee0b1c458893d12b202fc1c1859f068e25743c39180858f18a44558951115224ec1a3859f017e0e0c4aa82c70f0f3d2c3c348ab868e011c37684771156167c45948f7928a25044a1859f19fa251a463c5450fb21e2431888a3128a11dc4a046318c6206ec1a382c4915b1b342e386cf09664b7448188c712b622b423b8952918f23dc4c988c7133d23de47b83470bd6004a47bc9cf13da23dc0eb81849207240c4fd847713e519c63388f5520da1b342488f7e92cb0c541b583d2828f02fc317835b028d255e09b813d17a9222e8649010910715fc2f185cc90ff14ec8294805821e097420690b08fe320143f8487b8a523c7243cc7d30b39105e047841690ef199c353487182d2067a416c585047e20b2432ca25144e1bbc4ff482f8a0e456a414c53b1f3d1e5e77b85790f2e002478c4727846e3f62383c585047e1c1a11cd09f047112c683f91b08797194432783ee847320a409f81270266025c2588239079614be28290e4879704fc0938133012e20a42588239007e03d401583cb0a5e1c9c02b81ef1b011c9e015872f20ea452c6d7452f8a0a34ec6c643cb827e049c0998097105212c411c85051ef6026420885d7079636546c3821d03de45bc8228dc48797141401f80f500560f2c8a587350e723bdc398852f00ad0f2e282841100463dec04c83cb159243a4290842f242240bc8bd452f807e07bc78c90451b1108e601f80f50056004c11c8231046e08fc6c78d831b6e452c0f78726847336a401f8ad515a203d4015909f1b0608e44178db721c61cf439a87391f063bdc398852100ae07a40f78d8f0786218c6dc840d0af201d412982a90bae165c2cc852f0a4619dc2178435242a47641ba482f8b0a20b629a923e8473360c11c822b232e36da258c133024e025c05d84b1105a483c6c787371b5120b64148133024e025c28284b122e634ec63f44b1905212c40998127105a025a258c8290266049c04b802b027e02ec9078013105e36a402688651b6e452c39e8eff1f0612c46dc86771cb92196129882f1b6e427c77f8d831b7207bc2ed8f2c905f2b54568823f0b0a3c7c294923e8963244485784b1095a10bc2679130905b1414416905121ca3222416c02b22961cf47c1850522e641145388a6f1906322c29090051cb920a60998127012e050401580bb00be36cc4148d9101ea20b46de914b0e721cc44178c87011e3c4c84f8dbf1b0a176c0f78f2d220e015a417c03f00ae07bc84f8d84905b36444168c87007e17dc6d584110a12370484f87ab1b0a36fc0f7821d0bba0d0a416c08f157520ae8a58ef91e3120a60a081271b6618040998127012e05041958db2904709749564819885e188c84992148a43121c244909307c610d42904811843a))) (q (q (ReplayFast.packedGroup 6 0x177407a8d3087a71b547778489063e0f4c17b81048d3f1ad42738a290bba03fc59d8978849b092c86682410daa264c29a8b95172e356c27389790d4a1a7c0098b53132a093409f8c4c932b004c16e89aa92f314d456585812329092e36a8f891a7a090436a899304961ad451485dd12f23ef47168c2106db0504698424b8b4e34f412086d5132639dc4d8899f0daa0904125836d1c9612240f78f0d064a26524d8c53516a526ae36a8d5b1c9603d416088f313d6279477786df13cd267e681899d9c5a45048a245a78b0a2b2a29ec53d0b4d264e5a68f5d15951e6e3cd8eaf1405261620690aa92f703c46a549799dae17747384185969a0614365497787ae243c4ff4975a316120c6d945298f1a08e211ac2350a5125ce88d874b8e96443244bc6ff08ae12e2244d2bf0912225c37d86e91465225e24492bf14161b8450348899112225c11c8d4c913b0fdc8fb46d1890a1b4216cc2d9233503a602780e88dcb1bc4372479b8de622721acc6510f350c46371831083ab4a840ea40bf86b202fa4b8d263233910a62468428853f0db414f435386f20d4a3cbcd2d1e611a1602d879686d7086c34241d5a3960daa019c03303a9035618780d482ff016c0bf489b8282352a44bc889025e08e467f4889987a2f5c0958bea89e3066425644eb912e13ac2788e06910f15149258c96884b109444386f30df2226a443c8870dd6222237ec6f10df9259e82f86db0dda26a244bd27b1c1913ae27584e31c09111e5148a270dba27fa1a5c34b002503a622380e8912b259c0094425912e225437788848043109401046fd8dee1bf4506486590ca25c451586f9140525c637986f10dd62802372c6fd0dca284244ec6d90de228123c1c89d0f064af4443496f938a270c37789b492db417c60e8996873f0e7c3804809901238dc51586dd140125ae05790f502350fb605784ce868b0d141f689f6868b0d141a8834913dd0d164ed834513bd0aee15d801292cf259c623896982862f624b3c14512cb04fc6aa42bba44a0aec62344cfa1ea045a244d2bf1e7e289437189fe829f397c0a78ea9099e1bac5074241848212223d5c37706ea0c547a844898f562dcc2448965047e15ea4b2c7ab18763ad44b1c1450025258636a850a92bb013435c8e9f0149256e86b904c8cbf10fc25c452783d2015a168c65f00fd05960a88d3e81f7059429340ad806e0b4407d80ac92b300b40158d22857704c45f642b585760ad417982e5251d15160a8854492af08e40968d0092ab1b1c35e850e92a742cc20349518116402a213c4ef01ee242205cc021084e02e24a5c01b0229186e30d85a6929304ec0998d5e928b04e44a24947827604cc6b049458266351a16cc13b02723a92058c1ad05b2414c05880209287162c7ed4941866e046249ec585127924fe71c87010b9924f611f8fb685030e7c14045e7846a179a071c0e303010ab68e582ac9277005c87d45298a522d4a131c2630fed23c600e825111e124e624289379f663b42490c42b01850dc686483709237021c80649198d06482c83145e38666419a0bcc2ff05f205e47da45298a523c7a164c48b059110e62428fb31ffe10e486d44898afe178c32a8488921f23d428f83a90f9d241e118833322a50476070811c920b406c651490388664a2484949018f0e3522476c58b219223b241cc8391fc523fe3dd88fd81463cda298d093226a26c429848f7a59238ca47ac3a5222123c613e821091db195478d840691c304f45f448c79ffa1372458c231204922b619a82128c9f193c32585709157199c24b48a1a0fe3f8a445c12f012d220e36485d480c708f40314771886a14e489a43ff80220ffc3b881c0903717d440d45499f6200747f592f2891315fc78e85e32556122429485490b4e206c6f4888290f708ac1148bfa8ba7193c2e94243848601aa40ec031214d20161d382908ff70e046e544898afe21ec74d4487872a3f8c244848720fe424c21a9134848309042bd47f1866646823eec0af007200823ecc11323520a323e6c41d07ce00e421e479b8c7e3b1a3c9d0d909161e1a3c4c08722d51e1e0578031022e37c40c0820701c51e0e36e86e311351e062bc85db1009036e40380db03011dce1cc90231ea90c5e1cc92ab1ea9072e18b81cb05ad1c6634484ac8e1703fc849907f0e0b10bc25542a185421f5a380d06516ca1b3a368c4f7080e40bc7d98c328d8b0ccc34ad0bf042d19c61c1906a86cb085c1b282108c8b08a434a43118c4e0c421c0d01b012d0c4618886450ff60e02324c2eb20b518c60918d068517421c00941f5851607d2317c3170ae518a62fe85f70d590f4617682f907a10a7e38a829e8b931304113881d2255171e22780e509b1170e600868317f5169620290e08593161416444f989f21c622cfc64d1e75133e373859e8847108c26745a387261c122d0d28d0f05146e91b851a8b3f175c96b454783064982183c64b239902fe18380be8a8b055404b44cd881e145214fc29f07ad127e1cf87cc893b02040c6808488ef077c2aa445d8c860b721c4c22500c23be4087438785d63daa1c2cbed17b204ac62343538fe20d4c0234383890a10d4217888a85930ccc11f910085630b241588139027a04d45ed437f9cae046a03ec26d00f90dae13e82c68003176c112834304ba0004795432184f6162c10b8211065e) (ReplayFast.packedGroup 6 0x13c06881051c76352410c81f303de2dcc5ba8ccf0936121c75d41059c76087c0f78105255e2dcc5ba8eb52592333c009849b1d760e54893843b21ae068c0988da883470cec4b541059d6a352c078d2c90286004a068c04f049a03447c38df9006a352c09a91670025034671d8eb50a1a03448938433087611fc10f898d0a46002c75e8b7316ea3aec84990350d7a199c2e685590e39034675a8df9026e352a005c4090bb607bc01483ff0015013e84f80f10e46068c126804f14aa30446278a5703de03446238f870a422f6422d882f01ea176c0098251189a0b04405809f05a9034652b8a5508fe13840688c4d017a202c77f854d1e8a10fc5e0803d1042173420582530d664b2a068ca550bb615e48b78bc122624acc026843f0a86154406887df0ef61664146867704a61a92068c4090f621ecc25d85410225013e0788723034609343e087351dee013c7c380d1020a4bdc3e087390e623384725881f1ab5041604f87230bb6043c43a8ce3020a0942068cf870f821cf43f98f832262202c8f087e70f1a034411c8d5a81a30fdc29084072566152c2a1804d1e0a044c29182530f6a42bc619404f8f821cd402c849d013e0c9c38680390e4202f40288eff0b7e153432891e10fce013c7a2921f104238e488f81530cb618bc06847218f821cd477b8ed719c2446c5b781451b72052c6d380128e1b1f0439a8ef712f202f432891e11e8a20841298cc30f2d0c9e77b8327021e336a24ec7c10e6a1ec439e87f30ede3e0c012872322624acc405843f0fce150c24e8ed71c9605040f78d5b0072039c0d281c1037a148c15e83e90b573c0c066449d809a176c20485791cba044c2dc867704a61acc488895d093a42bc0a589750e423e2425d40f18346093405285ab01e238342898e4d09d203dc0f783568b57029452a8c1114ae2ffc0f784e901ee0d5c2868f870a42040442885db1fc631321abc84b10d23a848b040f1814a03c47c3810112b2452c39e87351f060d5c97b8e0b0ae704cc6ad43578e46176c20485791e0a209443a88512322148c12880f7012e24ec1f340f1814a1434078803906ae02f477f85bf0a9a19448f087e7009e3d14410911f0cb615cc4c390c486af1f0439a83571c1604ec76b435780b2176c193888d09d23812078c7c10e6a3bdc286810106ae25e405e880b0b7e1f5432891e10a463d1407885ab10410d5e2ed888d08ea2142193c5db0af2209413c41a3a13e0d5a082c507078e1a748ff81a30e4a0c9c082435786ae3e1c01c8723187638ec75a87c10e7a1dbc3e981ef0006204415e80eb248a14a60978da886af0d5c3868c3b004a1f0439c87311c76352c0f780f500ae204401f8523199e0f9c00b852888ef15ac23b857480173c145b0800b0fc513960ff857286af09340528df906ae13947c3884d9d6a164e09d8c3a89cb0404272850d09d203dc42544e58a7600ec1f584e901ee2144425884d094e164c42a4357849a37e4052872311e2139424c850d10e62234128907b06ae0e544cf8039110e43f494482b514261fe44ad488782f6221c42d499f8202352c079884a91e323c44bdcf871d6923c639180a502023ad46fc8d4b01e62144423825111e2164c42a869d0266313a478c97b1bf10d5e4788f911fe609f41ab497b987638ec4bd881091e3162c4cf88f11f21267e2c58f9104fa40ec00e80491fbe46b47e340f19782325c6538c6f01e220424cad07f1fcd264e21e83e492f33b5c48ec1411ab51e5e637814119b51c363868eb48ecf247423c8a208e47087c1128c108e1b226c61d469f8412080c93c84068ca712b421786892125119e88b882f078e1c8c290445b8a0e20bc50c82511382116c23389bc88b7141c41782511432270423a845b11b23c0c4df45178fce47921e9c035059626348939131076714ac0848358871710bc80e430da24e263402683f30a9644c41ac8667083a1564286844d0e4a4b2432441d99dfe433c05e4045a03a101a000c2250bb615e412e840d0e1a000478c881321820c342dd81d90a2e01141c58766849b39cc76f8edb07a6093401a86531f8233746a4803f04320ecc76e85db068607bc84f8e468ca73b6c1268e07006a459c30e8f87026a355a1d9cb8f171a121a126ce7318920894126909f1c8e00b41d98edd0bb615e40f78f97093619dc3cb8cdc876739cc624802d0f821ce43988eb710160eca126ce7318920894703909f1c8e3de4126873d1dba3e0c2ed8f050a4641546ab8101014a03c4428424d9c0e3de439c8731049a33740f7803f037e03c47c38d5687a73b7c1e986530d3e3f44723469f9ce63b6c76992c90c3a088c0f7869f1dba126c66e92af0286355a34fced3259218744c6858b224e14ac5c78b8d0286355c86b86bd1d6e15342e646539da6381c964813d0c390f4e76f83d30d3e3b7476d85791ce6176c62482250f82009439a8f971dee19dc0878cdd0f2e391c01d8eb72262194c9594797971a07bc79682531d6e013495985510d4b2444857816302ce1e5a34fcedb1ce6312476f824d0f82009439c87311d6e0ece66e803f171e2e342a68f45017a3bfc0288e390b9a119400d80151fee1af432d83950ad615cc1ac81e907660c8c02b80d101ea355a1e9ced3189204ec703424d90163ada125c6d50482264c69e824b219a093435a869f0d4a0f4c2738a291252)) (q (ReplayFast.packedGroup 6 0x147a241c4830f5d26c6616813517ad11ae50c846a918f05cc463926c935737c483c499f84620cbc6cc4937890a117c27d893691bf0f0c11891b281631fe487e4021807602c40104705889a108c382431191be0c4446d498783de45b23dac7b512f310d4193480583de20121a1c1ef06850ffe01a83fe85731efc7ba82b892ef17a407e400180021f02360c54d1e8a17a436080fc92eb03dc07a8d18821b44bc08645af8bea16ba2a7c03d0a9d18ae0ae918f067218aa033c08700cd16ce3d885b292d705cc40147af80b615e43d7910c8b6711fc2d982788d433bfc05e854d007a1a82033c06710051b0636085e90b99256e8118bea927f14e449dc42f064f0f2c19349199dfe02f400a865107ca3b442df48d18b7e160a119c229058208cc4684581a28a17e42538580920308e409f89009033110c29c85071031110e3da83e3242a0f9c21a80172101036601480271a510106020844301b108d62fc8234920313042d0c3c30b4123c617d91c6911b3ecc1c148878706117a441c3cb08530e0c86483e507c6005c21490928bff4b148a240df9f5a43ec13580de88cf141c2ff84668b4308c42d048198a4212b42558689103121d6115822d1c6521a63ad83f08b03451456583cb0b01037e06f81808a2f15145b741898d7224440b181890a2d21461e3868b06e920fe2ab83e68fbb03dc07a8d0a8a2f00e428b420b84161f7241ec83f1eba20f2350c43f1dee1ec403a84b904a6472231ec3c304620ccc8d9836f0c7a1a823b3c3cb02b51a86353858f0ecd19ce33986a08c1303dc30448258a72424c3fc901d06760dfa349d1450a6a1d6c2ba45af8d2616ba189cea10625208605780391c62435c94546c7886633221abc08d04da08c47fd4271802e0f9a0a9c357079609c2067c153019d0d5e2f680bd0a9a0f2c22484451e8a173471c86c71dda424c2b742718bda09c41ab40cfa1ae033a40fc98d0a56449c05e85bf06b343241ac47d3920e1e5e20286c48ec31d8420290fc8d4319d4203438fa53608fc2c2893d0666085400f81b103660a0c1c782f905ce0e6c90086a124be16b233fc2210446312a0cfc67d0cfe39f20afc15f033d1d9e87f8e3089a71a0c269906280c3089400080608e97447c44147278e963dca000c73d00021cd2391c585047e3f3a16ac76708c60b521e0c67b0cfa33121dcd11f0e4d0c061e083b906011c2e1c183e4849b162c8948fa682ab32dc0aa8d8e81fb03f40058e7481fb03f4005824d0e1600d473283ff8ee2449c21783fe849b03f412688fc8e17093407e800b1bbe39c409e8013203604946c7424d81fa002c28f870b04991c862df91268e17352411e870b0f9d1c6621581048e172cec07f898d224e3994291842b0c7e3f4429585bf1c4a39dc11485790e4239c428385210e321c2a390c68303573e6c08240fd8016308407e8ddf03563e1c2a0c1331a6106ae07e800b1bbe30840cdc13b1ce103f600587210a3e093461080fd1ce21a74283822f086e3acc11c8d3081fb30841e38b3b01fe05046988541196e027c0978d8f015e0cc473281ab1c4a438c39a8ef716de052c0cd80fd02a63fdc72d4541984205046988039167603fc732804d25660fc42a585510a820b4c1668f8507da04bc6c7472180161c8461087cf1f0e04fc698472198421f3c0a28e708e3b1f9c89840019f1e1fcc77b80008e1b15342c5893e8c5f15140394615866e46d486a837301be1e72304c0f51a2d16ae30486148173013401a808723c64abc4c486b9100608140b182010172101a15cd1df05722462243cf8702010d5e7a2921e838b42940e2430d809a1f72005c00b049a3b8c2d5862f213e3924704803503de13a475c830d0ee2121c893406581460192186ce0901ee14341ab830d01451a9687a89008c5f16ac0058ee3049a1c3475c8b91172618bc28386538a42263432991268c5f3b54724802903de352410c8035131a449c291862f0b7e138466f8ee1081600fc08787430e8a1d1c3b48731059e000c02b82bd01d6118c07a8ea71ab20554352470d9fa216aa352d2451b6d16ae00585ab0d4a312c70486b39f0e04cc6ac46a59daa382409d8c4a8b57002c1268ee3213e16ac76a8eb90a0e312c7c384671ab21a1609f80128b573ae46258e49043a3ee439a8ef70b56337c205880f021e094c770858b104116ae6258e49043a3ee439e876f03de00b40a08d59007244c495980e7034a06f415e85418fce16ac06940b1807602c2010c1ad23d6008224ece45058235521a5c4a3123d0b56230892a81a303dc07a8d10809f0dbc1a5400b849a013c068898d224e0b542df800b03e610bc6a482190a821a1424d8b97172a12747724685a13e07a40f792371c9a2c6c24e45419512338c542849d8a0e148438c90928017449c215898d0a7214ac291909f0c5e127423f8d490432002c2058541172e2e549648013020a1ef477b813102862dbc6dc8d5b02960fb2317d2af07a5150634287df1e09002e653800b19c112767228ed70cc6336a16ac98d0a72449c01a82d5090f10bc47e83ff87ee0b2c193c52100890b5689385bf05aa138419383ff08b7028c4c843ff8a1a449c2df830d2592383477285db12ed0c9e1e988fc861b00d4165830c85ab427c7228ed9170e3b5c10f81ef061a126c66d40d1809e3f44068410588fe138434184a081a3) (ReplayFast.packedGroup 6 0x4d43318ab90089038e3e7813501c5045e01a80ab1f0e43ac893842f1f7a1dc4035848b251a459c368811702922c54022414984ba086420683a5026a34a469385db02c9045e3e781351a3902ae7c390eb224e00d41f3852b1f7a1dc401a916701561f3c26086631a3e047c6bf40ab885e02ac08b81230cc604d46824117824604d467d40e380e22aa402240ab82462b0c5628fec80cb00d40c190a900c902a60a88db48083427c08b8bc3005e010461180a9188e060c24d40a99826198c62940419a7a045c6098bc3005e314c1148117188e00bc5e18c3d18a213a40a886010af20a142068a5b14b2297c52e81830822143c01f80f7048e1b543a187490e8a1d1c7ba87f30e621d8c16781bf030e07a40f581f107420d542a1854b055e038c2e086b7040e0cfc1d787a90f4e1d4c3ac8041015202ac0a44207856241e405780391c6211ea071cbc318a20544206818304a616d415491d5097a08c45f7847d056226ac1038f390072038a157c3a1188e18042bc82af240616ea1aad2f507e50abe10c823118620ac41aa803910f108a607b8c3d18a6311c3e28c570bb2180420a803f0af208a43a487450e8e1fcc3b182af07521cc40f481be8753311c86486010822137c2068a5b14be0ea412985bb0a860fbc2b7844521250ea60c182a90742061c0a5814d17de3f0c8ab80af05610abe62b8c53053a08c461886ad075219f4504422998a6315c2ec803f081a261427a807517de052c12984911e2e241c61886ad1f7608a433e8209138d045e84f811684d3140c92e4117855e00bc1348183022e126e04d8aba84d3060c08b809b04d2121c5df426984d2121e4bc841484d3303c60f86631881045e69e81830b62045c5e380f71a862f1430091fb1796176435a848707f9045e6a182690c0247ec07b841109be0f2c20681830b623e1c02985210202045c12381510e8e1d8c167818708ce126c63086b50de612fc22a8185122e129c49a449b830617645f0811f026a2fd402390ad1f5a14cc135818088cf22bc16a817b0fce039485d411781ee104426f91fb081a16c462c8c5d0bb206144978467115e05345f882d50fce045a16ac3f107de0b5400a855907cd119e0c1814b100e13d43a38763030e1b8c917892a87fb061449743778c0630e2134cd4303063e1c0298a5317ae26c408f8beb1f5a14cc87d880704d609a48de411d87320472157c02f055e427c6108bc1182200fc08780f7005207bc77942af805e3e1c0c1809d020203dc52a8a5718760abc21482311782295c0c18c4902a213a4421884b02f6144c34e80c2855f2f64119c1350025030e1998fad0a6643ec1bb8375072209a405991f0805f001401780c3046632648758de11f7a427c70886631ba108ce002802f13c6030e66d8e05202639c41198d550062030c3318fbf1da908ce08787450e6200fc01380f500ae07bc061cfd11c8900be0028bc3180208cc0178c23018638b46294233988e16c45ed802f184609740618c530bee2aec20884ff0a1206546288c5701ea1ad42ee88e522fe24ba061c663213e304a017ce59188d0016002802f0466030a14cc4f720d61edc81e4233846629cc147c7711276449a119c233081a47ec7de909f0ee2449c217828f0532097415783fd1c3e375401f85dd130d0abe12e85790bb6198c6e98dd9007e485a14cc0ff064d0a3e4c6852b224e10bc3b883cb09ee01dc01184b0846708cc64b8ddf014600fc08789910e8a3444398802701ea3f4402b824983de373a119d0eb1f7a00d47c387711fa238241218d1102020b746e7801301ea08ca061c02f018632547de909f1bba37fc3318dcc818700bc8758df8805f2ffc5db8bfd23f630240618bf904ba00bc60285f721ca01dc26f8c030e4e3d7c04b402f97fe2ff48fd8c09176e030c5fc85dd04ba15e404d803f005d030e5ff91fb1812290c2d8860100ee104460186b51f0e16045e78101180a061407a8248805f41bc2de86b5180500160178fd71f7a119c8098f871fa2449c4c68d490856148c10c828f18de32dc653802701ea07bc96480130582000c3b6876f0ea21ccc00280c2851f352410c85231fa200fc14c825d021e1d0c3a487451eea3e3c3f9873101b2176c24d859d10260abc14781ef0a0e1b7472640d99ab2392406c87ea855f043c3a18f750bb6126c2ce81ef0cee2c7c58d852109590a6621790131e6e16c407f8d31167639d444180f5212639cc1578507094e06640ca86050a3e176435a892d121624bc3348298855f404c7398b3b0a4239d42d88653055e181428f8f5d2411119e66790131fa2352410c8e651d72198471d402f805e141437f90e508cd1bfe017850514722efc37f841088cf00bc2828467082225e601186ffa1d2135e217897888cf427c6078c4109ae026423344d79882303c28284190c02119e3318c1e805f295c5e08a55187614842ff909f1822312c0178663184100be61d8c4b09ae31247c38bd901ea009c52b802f0026119c62784e712e616845f6402f9f0e2f640948bed213e30441148f8717b20b0452a8a57088620642918c4f0bb219f435a84e70b3a1f8c3f290430c5a1ee401786ff001a11b406144d794aa295c214449f893e135a4dbc0991ef5120e20684e7090510c683584310da1127e24f84d48f03305c3c08bb8936b1ad428f47af9e6e30ea0cfc7cf033e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f14872815502be10440118c27149a147c2768c1f21d20d745e9812b17ce0584248910b240a13643ad864504a218a40a3839312dd057e27f90e50f8a302c60b8c1b021e1d0c7ba92c324263034291920507ce2f9401c812b17a1055627f90e5008200040aa80e383de038a0aac4ff21ca00b420885d70f8a39f42bc822b1f2e3a2c0cf8523240a0f9c01c82391a65038e01f840d04ba087407140019c9e389c5928b21000103ee2bc822b0bb23a2a037c601228a01bc07d8aca823b0264300905881f7042412282c281ab396406140cba216047426c40c38186373c5ff80cb066e377a065cd3d018600ac6e78bff1c0a1034704822b013a438c39e87351f063bdc90e880f1c1a094c0a2886f0025030e061802b03c60314065803901aa38b419b803f081a03fc59d8e7521c6051439a80131dee01cc0a5835d1ce6369c0aa40d5805a034e5c28b891ce201842d48ed48197031406581e30186034c71689630ece03ec118803f07860a1407f802d081a08ac871873d0e6a1ce439f8f831dee1cc490e880f00e6094c12f80d502fe120456a815e81ab0cfc1428833025e0b7c5678ad31b761e9481280d50a4d057e1ae918a81f704bc6db40d392c62dd40ad8528819703140f180c300562e2c14280ff019649cc76a90e3007e1cd477b815b1b663a641ae8ed28197004c0658d3d1da9032e01f8b8b050a03fc20690e30e6a3bdc039814b025a1e8c6d940c78ff20e22062c1e30186031461086631c5a312a062cd3d18960104061802b01a6295452b85b102b608c45f680c51892138461d80c7189e26b428584830d6a20ea063c2310072057c21983e4818b295c0ad8bed090208c401c8579078629540628c3b0d8e057c62785d909da4bc4215843b094240743e18f830b2a148c1c4833506de084c10a82cd018e032c135801d01f607820afc2d3212614ac0af42d3a42a0e240afc33510a1031652b82310786295433b867b23460dd46278335065e140461d82cd05a608c401c83c30d8e3fdc311901d036603147bb815f06c9034e01c8a5514ae0aec0578e3118760e24295882121ae0b5c06943898072485416dd0d707d1078e061802b0b6239146088b1d16320e2471282db004a1d0c03090751c923ee409782190442360c00980af127a0ccc01c833103c60a0a1c4ce45028a004c58f815b055f04bc6c140c38056030c114cd111c0a05045ff40c38056030c11482af1a4634c419bcb63021d0abe0a082ae85b7043c71242af9c8a0cdc7384229818600ac20682291aaa348c69e8d5921c61cd477b880f09ea094c0a588950fa604bc68042298186050401580c30452103401f8d3d1daa438c39a8ef7101e01cc129814b0d0a1f4c11c422982823912061c02b18222f6406183371841030e69e804117b210b407a8c4b112a0f0c2bc840d00b608c41c292050c7a0ccc46f9251189219dc34b898b08fe138418c8403104e108421e402b9f0e0abc0618005005608a416d8d0b0136198c55d8d1685b700fc206850505b6097410e81ef01c7038c8b642db8a0a0b6c8728d3685b71414206822b21c61cf439a8f831dee13d40a587650a3e4a148e887cf0cee3eb47ac8cfb223634d2114c0251a1214bc08b402b855e030c00280f5005602ac114809b090e3772114c13f01ea02ac3e78505045243942828071168a049c6ca8e6b1d664374221869124fd08a6282840d0af208ac87187351dee13d40a5822901c63a2a015c00500560abc06182db0136372456f8adb157601846ea42db8a0a0e241d490e50a0a2ca459582db1c810ea6872813f09810e260158389075214140388b1105b6388a1d4c591044e3ee439a8ef7021e04fc3e742db8a42484425586a312750abe061800512b20abc16d433781ea02aa16dc40d1a62348c01f825d0cc608740f78d5922da14d42c285dd10363572157c40d01ea0abc055813f00260b6c4168e7485b704fc009807121c61cd47328ef7110613d4739814b1f5a0552157ce25163e2c7458c8b1b00c2392471d81658a4217fa061c00502ca180420680771e92030c6848d15007e34f468b822b21c61cf439a8f831dee203c31782530a6634348fd92231a35030e3008f4902020a1407f82af027e0b6c69e86011e920a1407f8b05098208c40938dff012e148487d80c3205e02dc8bd42db81ea18047a48077081a08ac87182db0e6a3bdc40784f504a647ec29982310a8a23642ec8e1a85b703d403b85b1027e18748fd81eb008d0abe07a80770b622b846e98dcd0a4247ec2ff8dd91baa07ae2ec86b507f9059600281651a46344455a8d3d1ab208ac871873d0e6a3e0c77b82af00261684680911b1aae13e47ac81eb1ab90abe69e8d59156a344414280ff244635746a5881912ad059669e800502ca0abc080809d1c1203d4115884704621a12157c2af17262402157c959081a15e4115803f01ea438c39a87391dee1cc440784f500ae094c0a581e904523a2c2eb85d9027e004c8cc921a8453148c1f380170d6208e20f5c67723a1059658f8dcf024e360c2d08684822f34746948aa515460182071c5d7082101960178065008102ae014803f03de3cba032c06501564a3424580e3022d05269469127085e00d41f3852b1f0e1dc4849917b066e3acc8da84f7100e0b6c30a40e3a1d6449c21780351f0e3ef43b8916701c6052433184c08293) (ReplayFast.packedGroup 6 0xb5e09b8bd6835701b4020802b01b304dc5ec40c5a036004a007c18300da06ac00780d9030601b40628e790195003e06280d9030601b4007821b812a2032062c0d9018a3df416b40c5830601b40628fbd01b106ae02f80ca81b30b5c4f181ab213e16c406c82df00da060c16b805f005e0ca408787431eea00fc9618e4904360d0a16fc5d70eba002a0d5d09f05be01b40c182d700be00bc06c8e732592389473a8579002619143419127131a10ac29181aa81b30b5c7de82d71fd20b8c16b80d906534b2400940d985ae01b40c1805f005e043c3a18f7525862e445c9835d021e1d14398803f1fa20362171c2d71fd20b5c96482d700da060c02f802f05be2cec00980ff02860d7469842dfa0260b5e0c182d580da032a169c5370b0a2d3a166c5791d590a4e716869284c345341c741a38c26068a0a7d295029d097e01692ba8497102c3174235a56218aa110d2950469002e142800a840f12cc125419f880a2d7a074c1b11eed02d605a80e882b34b1c12041179df60902088c5e504810356242888c80c335646988aaf15660182065d09f0055030e0b084910195016e24a89408057003c08b80d5018600ac088819f00b614d42d480390b0a3c3c0a2823f233d016e01580c301aa045c0078111033e016c03ac09b00e7105420985fd0a1d016e11083cb02220a1407f83550a9605640a0805b1a2e00e409783e707ca0a4c04b405b881a0a1407f83cb00b615e487181450e6a3bdc0978279012e002403980750296094c12f803907ce0f94481820684bf1f4c68641598442180420883550a960444206850f050a03fc1e58e1715fe2c0411590e3007e074c39a873904a6097c1308ef70e6213d40ac81bf03d222c41034221822208846ff86631bb908866ff840d045605040e98145025e37ac687809704a648a20cfc19f0b5200e46898d3d01ea02ac6f0419f9c1e2bf457c802d081a38440cf822b0c021044287803f21c6074c39a873904a63bdc39885170442344c161c03907ce0f94149c5390ff210cc022422181ea04fc0df8def03d222c2088cdd115ba2b840a28141025e372c6848097016300e4058400f81aa045c061802b001e30142fb85350b52451400a803917fa2aec87283f10936143c3e68693053616ba007c0d50056030c08b804117ee00fc601866317f22ff40078111085610b41f28039179d04462708a43148a04440f0c3330462078429c87f9080e407405b811a83c3180420a83e707c63bf400a8039041e0fc43ad8293227104462bc847f081a170c43d84a10f861ef47c18ef70f6216642cd80750a4616d41f384b9002a430a007c0d50082045c601802b01862fdc2bc8bfd0cc62fe4300841106aa152c287803f09c211fc5218a45081a025c28b854516aa1d0c3a3800f0f7e1d5c16781110976081c1948455078a08c491e84a0833f2bdc57d8e1100c237820acc0f901de0b8c3af812f02b1053e2fd85850f1d045e06180d5028e00ac06180d5022e1f140a7819f013610542eb81e102fe208c6f2417f805a198c0bf41e19c22198c6f0419f8f8a0a1407f819f03c22c141ae81411a2d078614280ff005a4aec586835d0282346a0cfc601005a384470a8579045617647458f970a463f241f38def007208c40808d1301ea23620a7c7c51ba22b8456f8adb15ba37646ea85d90cf600940308dc90c0237341ae81011a120b5421680f5088a244c8a0892c822f030c06a8041022e051e69e849a822f2fdc3e28c09180a198c2ec8bf90c0210446048c050cf6290c52290c906ba04045e7842d01ea24b44ec891281c7108419982b081ab0354061802b01c6051c0a7833704ba10340cf8141022e14d42fb8b5703a5045e12e840d004a074c0978117043208941108e911b0e00e487e887d16561e7a0cfc001007e009408785a90bee1d1400a80390e62349407a8e3d00ae0fc40f48692829f030c01580d501c6051c2d880ff02aa07840cf814f1e1205143e782c30a6a16a42fb8e2d1dfa00541f887230d250b0e28f81450f9e1ad41e584e112e6078c0a08d951a6e091694480c7818e43f20a7c141025e2cdc697814f1b19067e7338f090a3e1ad40f1819f1cf9078e20685790456438c2ec873d1d161fcc29185b907ce150c87341e1805a39ec784851f25763a0c0cfc535228a17dc2c28f1f02bf38b430d40b181620f9a0aace27162204bc0a08d7d1a3a053e01c83e707ca240c0a287ce828f01040a3814f02aa16a48a285f7002a00e40af83f307e215442be869303330bac0ff415f808205542d48039015603d45eb4155881a3c24730815508fe043c05586630e8e118c63082cf247105563318c58829f16c40aa85a9228a17dc00a8039183e2aec87283f11e1206140cc841d0eb6147c4ce814e82ab010461284e108fe10346138579183e3c2428f8c2b0bb21ad41aa85430b721fb43f787bf059e1ee444b819c828f01042068c0b182a11fc270810f0e8e0b3c60781470b52439400a850907e249a432f414798161e042a1835481c7030c06a802b09fe1f148728411004605540a3815f005a038c28f92bb168a0d740a08d3682ff4aec28f415f89fe4394206815f04ba074c50f8225240a04bc6c3415f89fe4394012841100462c440a287cf06ba481408b812b1af9051e0aa84ff0822008c872815f028e02ac33180f514ca0d745ee414789fe)) (q (ReplayFast.packedGroup 6 0x38ba039c09b0f02291c5248c0f0a8601cc1f983ef06ba005419b406580da12640324061813a00ac07b8001001e018406980a71a66047c6c8901b02ff04d43e740a7824a0274053813719f5029e04e901b014d034e8938433131a18fc04e80710a56034c73392c9008a1f3c0918d9081a70274065d2c9014f04f43e7406180e201b4020809b149a307c20a8073082643242fe90e906ba2764615810110a900ae000809d001e00ac5ff8ddf1fa23ef46e786631c1100ae07b806d00020184015849900823f440324061813a0afc03080ab1f7a3042030cfbd184100ae000909f01ee0274036800f014600ac08780ab0e8630447248f75131246bc4c6402b813a01b400780a31ce230844c4813d047a004a000c05f00da032c000802b013a01b4007805f01362aec04e800f01ee427c7c3806d00be026c012803f090e018441580ab1c8101860998d2e8057009402f803f013a003c03680610056377c41582bf1c11018600080f71f0e018415f80a7015606c2053cf87013a1502030c09d1f0e009409980608003017c03680cb014e034c000805f00eb0274007806d0935000684f80f7013a01b4007805f0136009401f8075082a104c26f8001105602ac09d8e4e8003175c3e2800f020203dc04e806d00be026c012840d0a3e04ec73380011cfa078c2bc829704563e5c2db86d7065e213a069c0390b5200e41f28433213e0f9c04e806d001e017c04d807521921054209802309fa424c1e58b79162e05fc5be4075813a01b4007805f00e9029e04e800f081a029c6ef825d03a2074a053c0a7001e0dba053c025013a00e409d80d2813b029c04e421384620ccc87e840516b2085400c8212839343ec06f81a3816e1b4204ec26b039202740d182e3001e01b43008d3d1f0e01dc89b926701bf037c299426b84d6027417181a31a7a2522135c09d00720a1407f81a305c6003c69e83e707ca3a8c09d8ec5173a240a022c3cb21ea0112109c231015e43f4914928906661014249826b1666463c10a82ff1b3907260d1809d05c634f405ac6b302763b5204ec1c91f0e07240d180b505c610341098253013a4a1a109c1d3045604ec722409d8462003c03681a300be027417182ab2452145493e887304560aba0e4c00f00da068c02f80b5013a0b8c0808f5301ee08c4423822b036304cc69140b5850a03fc17180f70346009401f840d016a06c47c3803907ca0f9c0e4821303d2015c397872d20ea3bdc871813b1f7226145938d85045b240c43a421384a600e41f3852b0a460f94219863f1f0e18040d18579050a03fc171800f246e435c80e90c9041e084c10c8fb90e7a1cd47c18ef70b36091c30e86831d7d084e129820f04260cec815420f846222b20e4c1d3045604ec71e41b1816a18040d1828501fe0b8c07b8025007e003c20685b100da06c403b820f00ae07a491b81c907ca0f9c217838f06ca08b41298824871f068c007925683fb05346d641c9807e0b8c07b81a3004a02d430081b100ee083c02b81e9001e10340fe81c8841f1cbc39690751dee438c09982471a4d072600c820f045a094c10882191f721cd477b8247039204fc6a7420f8032005c87d91f904a6074c090822b1b0107f63008077080a07f20d8c00f016a18040d182e301ee009401f840d0b620a5c12983a907ca0e3c0d881e900ae1cbc83a90e3245906c6118820f11620aa40d883bf256a146a1d4c40d03460b8c14b8253001e0064107838f801e25c40d1429782760eba107c231041e0ccc3e340b5850a03fc00783cb0c02105420880b51f0e00e41ae83e507ce0d54287863f08661564849901d0cce101c33a866f0e3e0a7414b40b587960a1407f82e30346003c05a85210852101c1aa858f071a424c2ad842f03fa0f921c6c7b507c507f62c783770c02103403681fd045a094c1c682191f721cd477b824702721872116c1d3045608b40998d1e871b006400b82a9041e0e343a783d5100e1ac20fec01721f607f412981d3024208ac0998cf883fb08c400c86010552083c1df8363245e12bc1f09138816b0f2c14280ff05c6068c007840d016a0f941f383370212424c29f838f075e094c1f8860107960a1407f81fd046225c20fec01d0552083c1c68ff7077e25c205ac00f0202180420883cb050a03fc17180f7034610342d8801500320fcc1f885510a960e3c1d4850f075e094c4b8823116d640941e291f303fa3bb42b086d3206e02d48db43af83a608ac91543a98c0210541e5828501fe432422284492126188c1f1863b0c6a44e46c5829b16d621d446b438f834604ec171436f82663a021b2c23106663eb487d91590f56007c05980e104d61a44253869d042a16940c042af855e39121a1c853124a103c495433787ca0ecc1f3432f8aba214c207892485c7068c02f82d485bb235446e85150e262362122c125026e34020d5c44105ba190c89a41a3a152427c122860100da0104015812503561264007803900a60f9c1f285390a5610cc0d183cb0822435c171835d203a199c1aa850f080e156433783aa85c700e41f383e5079610cc29c849920f21fe402241a380720f945298beb0346435a122c06d008200ac09281ab050a03fc52b8c3b17da09140f0c13d002506ae0d582e3079601b4020800f065e01b4020805300561264092813703c22f32197c49905610b8e036802b0082) (ReplayFast.packedGroup 6 0xe9447a8f87060e3a3406981251b3509ae1168053001e0a14036809b04d50c1e2df92f084d73e1c13542cfa592097612e822d80a6003c142806d014626441164259970e207c75a422d84b2004c116813d002604e46234259801e0a1403680a300a626440078053045a096403080530ec2003c029822d04b204ec608803f01ee07bc0df872d1dee091c2c58f171891096601c8c471daa00fc07b87c1004a1ce43988eb500ae3c040f481ef1c8a14ec7a6422d9f0e014a015c6d500da00ac0bd885b0e2e1c4c38d870910ba217c42c88610c4e0e941d1866a80a70b3c0298ff1060d014e029822d059d014e1678053020201b4818817b006a01b40ec8459224e03dc5568d4f04b20b52167c25d00a62ac4167881f1a950b3e0298bd9059e3fc492c42cf80a62f6492c805303b2352a166c63f087a188440f4053859a014c1678307860e01b401a845907ce14ac893863f0b5620e2183c035131a0f2c1f2863f0c1a10f43108838859f0b3c12ec00f050a0972167c00f050a01b40518f3700a604dc0998c46859b014c0078101059a08b601a898d045a0f92166c0f3050a01b404d824304d709ac20a42438a1a4a04425422d8c7e0b320a4c02300ed014e02981490bd6449c05584108293003c142806d01363c4c029c1011fe2003c142806d014603cc818806d005605ec421400f8002014c121800f045a05247c38d388293000408f8d97169239dc03681350f9e427c0a4422d860e014c7c38243001e014c11692c900da05ec08087dd059e0ce40a882d50a06243c1eb88a68673364c08f8d3485ab13a40a888a8801f090c007806d013600046148f13184108ce1198d5a848742a41218053001e000416a8d4318990b567c3800118b605442748c4d00da2f7c0798101048e047c3a38c4317e61d8c245818706ee1804631818508ce1be43738933116a201c917424385aa207412142e3914622cc1a488a484870b8c16a80ff0486014a197c4e909e63b7a121c035048624641198d4a860f3fc402942e3a1d60b560298f8700a6003c16a80ff05b7246461d42d5801e014c2f98077045a07645f5811f17ad08b68188053845a014c0078c23000239fc038881f1ccd08b6029800f045a3084167c06d11f908b611680530195034e893803507ce14ac29c85eb01a61a941e88306842b17ac10a422d80a6003c11642cd887a107c7f1422d80020974614419b8b12161c16d4053833643ac0078053045a036c61e4053801e08b48918052852f00e414b4053801e014c11682cd01b62f5c08f895a80a70b34007822d0be6014c01c821587ce0f9431f8214859b0b34007822d01b60b5a166c00f045a0b3401c85f3001e014c06d904507ce14ac29c83e50a1e10cc52990d70d1640d44aa83ab0ab21732166c00f045a036c09e8c2c855f04f461b422d800208b48758c54845b014c87581bb8002049409b813d17e62f7c61b80b11885066e00781bb001e036c61d819b1d6906ee0008c4d1dae066e3dd81e0801f003c00081bb03363a1a0ddc1bb001e08b47c382ab82663542116c00f0376218c0008f87026635920ddc00f0376036c116429787ce36841f2422d82763b020ddc00102763ba2055c4a31fc5003e055800f037608b402f806d0426036c92b422d9f0e0484116426b882617bc287422d8376003c055822d00be09760368212845b04ec06d8daa842b14ac47641bb801e06ec00081331ecd06ee7c3800102763d1a007c00f037602ac02f806d042630d47f1848b12e1084e04d8f12837703fc00780ab000206ec0f1c1331a7106ee03681bb039200044a341bb800225120d8cd61027e3a92069c43b0a560192007c00f01a6066e02f806d01363c4c055400fa13e00040698071015601b4007810f827639fa069d09f01a5003e01c800e81a7034c431813b00723e1c07f83e707ca10cc29c810f21c63ee4593822c821f00fc39a8ef71fba3afc5bc901e81b703fc0a940d38002034c7c3813b1d85034e06980aa81630f2c05840d380da1804069800104260b62069c077072d033661a8012815702ac07f8541019a04cc6a540cd8002054c2b940ab81fe00040558e771cca24640cd40ab9f0e000409d8ed70153218c75a40a7893204ec162409da03206ec066407589223e8c84c407392063b12032c0af06662d641e482ff05f22cca030c12502762fb2015c14d0151003e8818fcb20ee02bc19c843101b5000603080350b52427c032810f0e863dd4030806d000200ac017800f00e601d46ea8d09258604ac3fd40758156198c304407380ca043c3a18f7500c200d4015800f07ce148c03980d31ba901ce030803507ca10ec1f38065021e1d1c167806d000200ac017800f081a02ac331847508c62c14581835d0a561a9470b85451d4d0196007802b013a01840368001005e0194685812b012e406c0a187ce80cb01b4000802b005e027403092c90f9e003c038803507ca0f9c6ee843b086614ac0228131012d018616a802b80c23ef403a802a80c3427c07b802b00020274007840d00da0194030825d021e02ac3a487f300e6449c4c6863f014e10f420e81b11c9e38f48aa82cc836303dc055810f0e863dd409e812523a6263429180d386ce3c12053c10f0e923e3c07b80ab04ba029c72785db1f8a23da053c0f7015626342958125027a449c219898d0c7e4b245898d7f008a))) (q (q (ReplayFast.packedGroup 6 0x7443e081d30e6a094c77b858b066601be5b7814b0d29011e037800f0002011c01a8b071c02263449f83e480df3fc4023803500da01bc0ec87710bd647f42c580b6808f000400780471c1601b404e809b090e380204ec047001e00046038e0b160e01b47c38d19024e04fc04b81c91be9011e036804701363c4c037c00f15e201ba023c00f050a03fc0239031012e24647c3925480df003c48c8df8808f003c521891917f9003e02380390b52003a023c00f1f7a00040378047013a3da2037c00f1f7a003c03680b3048204442bf857b1e2614d424d90e515960a6c89c870f00dd02de32a840708b244540cf40b3801e01b4059809b022d02ce00780b30afe0cf40ac40b38bce003a023c00f1f7a011c2488f1f001d011e0078e2d008e02dc06980b3001e000403690e50936143c34d813b0361034e0008a670376315205bcf5f001d02ce0008c4d027604cc76b80759f0e356a023c00f0afe044420384930916011c01a90cb07ca014e8a0853d0879011e023833f001e15fc203848b09261254007806d00a60ac2023c00f008e432c023800f0afe101c249849500da014e2bf82410222195420a879501360a1407f4047801e3ef40238285001e0904088806d0aa5011e00780470482014c89187ce80a7093c2384047801e15fc203848b008e014c1584065828234d2029c00f0afe101c24981110caa03fc4a9868d014d011e007857f080e122c158800f0afe101c24584930222195407f89530d1a00ae61181331a65003e007804700a600ac03a80b70166019409e8001173e2e841ae4065874a0004081813100ca370a05bc0750056014c0238001024602ce0008ea5024a369203ac0b301a600c40358075001e02dc1d2802b008e04f408140d3816e00ac023800101a604d405b41038002019477340d3827a358205bc02b00a6011c0008ea500022d9c5b481370586351a015c0b3005602dc0698031056a10c2069c0470056014c06980b702060004091c1350c61040e0008da516ce047c2188d46816f034c023800f000202dc1d280650246370a069c02b251a122c06984f701e73ecc33840d38166011c007800100da1e4c05b83a5026a01946b140b780a600ac007861d00ca47ec47a40b3808e014c05980b700020b6205bc053008e00041578c54816702cc007802b00a60a14036809b027213043e087351dee091c837861c8167003c142806d0136014c0158047000230dc07b83a500ca316c27b80b309e60d7c63140b39102415c425406581ee13a40a882471ff2061a029d2c900ca014c0238001016604840928c54816736fc09d8bf280cb02cc0578047001e0a1403680b721fa0ccc202918f01a6253c10b8065003206da069c39b19660bec14140b781664904036912f01663c9c6d340b380a6011c00080b3016e35840928d06816f014c0598047000204dc08f8dbe8167406c0298047000202cc02980470002251c09b8c548167358409d8bde80a7014c8b4802b00a6011c03680b70166121427b904720d605e434e8691093e10744c68149212502ce05b802b020200040238975001e01b40bd80b31086040c07984f31152103c45785df01a63592081c0010a060b546b1811f1b8503ce6b3811f1b8d02de80d80539f0e011c0008053016e3da2069c11f1b8902de0008047013a014e029802b008e003c1428269016e09a4245928d09ee3c5c823906b1f66127c3518363083a12c408d851d04e102de1c3806d0f3a3eb2029c053008e00047b48053008e000404e40b3829a05446e1409d8266047c5f940538056011c0078001013a014c1d682690266318a04ec48b251a01b455e8fad066643ec00f80b3016e1b440c0839b129e0dfc7d4917b2492190c1b940538056003c142806d01e6026c946806d109246ec0818fad21f6068c403402b808e00040158ed701a60782015c02b008e003c142800100a6004c0c98215006243640fe848b015e37c404e42158002011c029823283270004023819300a74b2402941fd824636e2015c1fd001e0a14036845b0002011c015823283fb0004023802b0327004c09c8c4c8057011c0078285000201b4069802b0c0a3b941d6875d01462212069c001008e034c6dc92c90002011c0908c4c81a700040238ed720360004023813b189900ae34e903f0055014e023800100a6313400081211b7100ae02984990daa0004023800f050a01b476e800b09d2028c0154053a20600040238d5b000204cc80d8c4c808f003c142822d059e034c0c980f701a60b3c1168053001e0a1403681fd11ea408c14c90c90d5a085402384f31406242412e84c10cf6367c5ae8b5b029a25347b88312808f23d407b804704ba13bc5d18ba5052d09765018909225e3fd41a689ee842b003c029822d059e01b414280d303fa09744c88031081e449c1358031213e0854172845900a2153427241fd8bde13f40fe809b083109ae95a82e5042907f601885ef09fa0dc415a8438832724541eb40d380a609ac11691270866003c1678f870bd61044287803107ce3c4c03680d306720d240bd861d01ee0a147f1858b092e284c3e886670cde19d413b827b0b9a156438f8649032647c40fe82e2869300c422c81cd00d610cc3c38495067717ac1f38a1321250ce6183805281a7014c1358031045a03dc167800f050a01b42748151048e1d1c3b182b5030e) (ReplayFast.packedGroup 6 0x3a14715851f1cfe438c792819c80df003c7848025007e427c01b8001030e063c69c8d63096e359c6b082250f8204bc0e985df028a19ec39a8d0704a6351c7cb8ef7066615dc037418f804a03d40c787c10e721cc40c9c05703de0504728418f828239fa0c3c00f12f2464a0c0c03700020504761415b806e00045b78ec8801b044401b800f000229a4533800d17be00e40ad8c29213e3e1c14b83e707ca306462a85230856087c8648c5b0a5a061a006c037000200fc08880f502b630a40c08c370446009c84f8c1903de0b0402b872f0e9a1da400181bd0a46003449083e28303009c07a803f006e003c000909f183207bc02b872f0e5a1efc77b818118aa10b40958bf3240a316c0ce81879e12318a0c0c03f000200dc5338a690ce2316c5b78e9902963eb45f9415b8222056672c800e822300dc0008ee1189a044473b815b002605646ad8f8702bf051476b41598f821ce43988001006e009401f80f500ae07bc0ac415b800200dc73b87c10e6a3bdc007815b1ab63e1c76b815f006e00040978b6f1d2a36e20adc7c10e721cc40008037004a00fc07a805703d207bc725803b105104460008037189a04446ad8f871dae258c000803702b631320afcedd1c0604bc6dc415b801e00dc0008b97025e056c6dc4111800200dc626811102823b5a088c1110d09056684f8e4a822300dc0008b97001e049c2d08db8806f00dc0ac8037001e090428281110afe101c29a815f07c505e64558fe280d713fc2084037801e00dc0bc806b006e2e4440f8eb880d700dc007806b02f30254789406b806e003c03590c90302004c811818720023f8c246818f02622b4456a8178831f2e1c5c58178830f00dc03581812046162c7ff8ddb04b105e61ca8530819b0ae41d3900e80d700dc6a4821900d603340bc818702f6060400981510e423e2475a82b90efa3af44028e3a830f00dc06687211cc90606964803682f7175c2ef80fc82f33f4401b406b9f0e40c401b92c9002603347e8803500d6086401f817903b2054471d8d4b03de03d40df8ebd0e660e9c2ef8c2e82f3363c0948d3082a31b544bb40cd806e404c00740ad8cfa1a0c76c4037806e02b400780bd89fe4112054c017066d01460a08d58806f02b405e8ff1006e05442948eb4806f02f405680a9001e3fc477f8f0100a20f2c066815302f204bc77f80511e022b4401b896282f32e1c15d8037806e0c840a4415382a6055609782391a01054e11c8d54819b3bfc00d8b6c817b30ec056800f015201b404f80cd14aa295c7a280bd1dfe1534028801b16da0e1415d844914aa295c0a482e70e95052600a801b1bee3fda066ca5512321eba054c0ad050a036c066814902a202a414280db0a5102a60a480a882a3003c701889b1d690526142800f01fe24da069c60f243102b606980ad001e4bdc2f5919318822df45bd8ec1028a4b8c2608297251204bc6d740d3815a3ae40568c4b1db6102c5c88b9302a63d140ec85bf1cea3b542c1847f09c23924350861e815b003c056814925ee034c01f80251d6e17ac84f8f09232639a411287c10e7a1ce439d8f830e623c8c75f8e3f1d9607bc3a08057080211bc04e40d3a5ee0524056800f0816034c11287c103a61cd41298ef722362dbc0a581510bd63c242e9919302f205040aa8cff159a0a5c2c583f91fc505562f58f0902a905e66d581558b16418434a4151829202b497b80d30f821cd477b8b6f0296446c205822503a6094c0078da90b161b140099095031604fc6a540d3801e03fc73285eb213e3c2478990452326147c0ca815521c61cd439d8ef71e46446c7338d8d028206740698d2e829b103c4cb4149a5ee30fc00781491e264bdc01f85eb0822063c0a68f09213e1264056840b183e303c10f81ef14a6294462285df0b163f8c8b682530ba23d543378695052e22220a6c149001e17ac78491930e1a30f20a4cc3b189202b46108149188e162c270847f0816295452b88d10d4216fc60887df0faa087c29182550d82313a0a4ca5505b502b60078123029202b414280ff02a604bc0a28013186a36a20a4c00f0246033614280ff02a630ea056c00f02460a1407f80ad02a63ad2056c28501fe24640568f871a9502b614280ff015a24640a4813f019905260938da8815b003c05681238be60caa069c039240d02b614280ff05b6311a04ec67b1f41011e33d84ed061100de01b80ad035a08dc0fd83b8801f0004007809d008e034c7de8c0681a7011c71680d2808f0004007809d1c02027400780010292301c0a68e1d008e4b246fa9127085600fc5838b091c260d740918e190e861efc082414d801e027400080470292301c7098d19028604ac1c08df48293003c04e8001007e427c6eb8e1d21c61cd477b80d31c02048e5838b09052e185c305861906ba01141258e1881a7003c04e8001008e384c0a08d18813b02747f180d300da00d422c8047001e37ec57683e70ff2025c96481311bd50276069809d008e003c03681231bf62bac5768f13013609bc0a081171a1d048e0078bfc822f411401c829707ce16244aa901682072634166912681a702742c58fe30bd615341f785cd08ca1fd204ec00f013a2bc440f8df8813b003c57a8af1013a0d740078047045102de5ff80b38282344204ec00f008e38145ff82411c12381c2058145025e004c04b8c351bbe)) (q (ReplayFast.packedGroup 6 0x10ec0578b8b170e38c431181b3061a3ad202ece0500ba0dbc623405d80ba39c46238ed7014a38b476a82250f8200e439e8f831e0a148c75a896b100644c40b6857d07d101767028c47024236ca028c02100ba0144964806680bb008402880c3020202dc07b805d0222018c09485db07a63aea094c0510186040405b80f700ba0444031823d09de04a410f8fd107a638ea094c8d511b20b7428a850d0e361c2438b84b30622234a031c0a51d9e178c0314111826e356205bc0c3016e0f4c6fc40c380a24b24028805d0186018419990fd231e108c89885928187382c70492c90bb62ffc05281d10f821cf47c18f050a46030c8298dce818707bc79682530d7237e2033cddf0276308202ec05d1c5a014407b81010b0a08fc0338f1f0922123476780350836264a033c0630a6a08fc80d85850b5a1a3c89a908f1e3d018e052824280bb018c71680b280a301440f08dde80a3004c02881e102863442028c06700ba004c09e8bff002601443f28f231c122bc457a835d224e1c64703406783c20174031cfbd17fd01768d2801280a3382c9618e088043019c02880210f12311a010ce711dae01746aa81111daa176c75a8e7100be2e2c5c3804d2262008472281ef1e5a094c4ae81271b65017676b8e2d1daa3ad473882250f821cf47c18f050a46176c02f8b8b170e414c72281ef1e5a094c1c489111cc61864898816308990146033812900a2030c02e80630f123082031c789189a0e1461d895d04a6057402685db23d60ccc9028c11022a31240f7821f0fce3d3c3ec405d80ba4abc610405d80c6425c02e4063a55e313202ec87f00c62fb461d806314aa0fdc1ae848100ba030c2ed857900c63044624802903de087c204815b0e661e64004805708f24acc0ac88370aba20d20adc21f009a176c7c7815f0519018e043803100c5030e3c48c4a80a304a403380c300a247ac294805100760b2c1fb804d00420fc2028c36d123a05540ae805102b6094c3cb87f082b708943e0873d1f1e176c14681ef0282348a061c87f00be056c75d812f018636e20afc3f104a606220adc15b025e425c6c7415ba12e14a402f9131025e36dc6c185db03de3cb41298e630311056689892b30072039c10081888253019c088c23f1e3e14d48a2907d083e2672033c067022204a40ac891b188d0566009805f1d6a225402f812d018636ca094c96302b204a48f18894825304a448d8bec825304ac48d8bd8822304a4088815b188e02e475a415b8026225405c81431a9504a60948159a55e30ec95780c3057504a6009815f00be051476a8e711c8a176c0f78f2d04a63ad473181892261019e0948067102a30ea0a5d2af1875019e7168067112904a671681118026258c4b240c3809a05744ae820b231d02562c5826f0be644fa03ac58b04223f1c12883350666423a036c13b111500fe112822b1c4500de22c88ec801f3ae40bd8e64801b11ac2e44001801a38b4036800d007e00dc007800100ea01bc29781811aa501d60ac803e80df16a400a909f0bee451487283f307e2464c27f857d0aa20664149406d801a38b4006803f001e086c0008037007e003c03a809900de2f7c006806d02562fcc1308143186d01d601f8abb001901be01f800d006e003c000806f012a14bc62a406f9e6e00fc01b800f00023dec62a403f801a00dc000803f1c5a356a01fc00d1f7a00dc000803f1dae0504626403f806e000405d800d00da00fc7de8c4d027e004c1308238807f003401b8001001e404c626813f232e004a006c037001e0004006803f13c63b8201fc00d001e00fc7f4803700022e545cb803f00de0d746ad406f806e0004037800f007e00dc0008b95172e221a01fc00d007e278c007403f807e00dc0008ed71dba13845ca8b97001a003c03a8d5b213639dc16f92c900260ae43a18b6f2236052c6dc8687131901d601f8037000201be76b80f1001900fe0008037001a00d4007916500ea000401b800d006a003c8b28edd0816404c73b82df172a2e5c6a48219007e3f447259127131a07bc217916d04a64b244128013025236e2006c037000200347668001006e003462f8bab00de3ba40a0812f028a35946e280b1098101be0068001006e04445d58bad18be003c7c391931aca43a40938435085e371480e87a0801b044401b800f0002003484f806f09fe1f142088d3b0bae008c0c380c302b6063c11287c10e6a1ce477b87310326354c01c83e70a463a2c1fd84f50296136c1ae4193804a00fc01b800101ea409c02b418f9cfe04bc6cb415b80de003c0ad845e830f003401f8111001e01bc27f8411004634ec3e2909f006e00041e590e90856056c0c382250f821cf439d8f831e46063c1ae8d61008e359a0c7c7c10e721cc401280f50325061e73f814106ba34e20adc111001e01bc27f841100460352037c111213e003401b8001007e05640378187031e354c01c83e70a7214ac0ca87c10e6a3bdc0ad814b1d9200dc000911b1b622dfc5c083ec832b00dc0008e6c830f01bc01b80011f0e39b43e087351dee056c0a58ec9006e000488d8d531b623eb409f8e9280df427c01b800f00023c241e5806f00723e1c97883e7085610ec291852b030e08943e0873d0e6a3e0c77b81951dd609547734195806e000488d8b6f029606542968bb107da371a0cacb9f07da36fa0c3c0370002) (ReplayFast.packedGroup 6 0xba060c285012e060c47e4097812e0414065821f005207bc0608f050fc61cc431681c1000e45c2065d0eb012e032c0bf4105820a0cfc84f8425012e05fc84f8131824a0dba082c105213e0d22082c17f027a025e04b901b006a45940988097006a45941668223037605fc96187e51e46050c1d181cd085610cc21d8105203a3c5c15c4131a1d60cd204bc17f259207f41058131012e458c1d4420b82fe4b240a181fd806a07f20bfc20b213e05fc1a6828f049d082e0bf909f049505fe875805f005e082c0c1821b00e20f0c01a83e70ee23e1c07b91270a5604041d0842f0c4605fc2ec851f0a061a2408f8eb306fd05fe3b88071078600d41f3852b20fe449c2178f870b6205fc8bd8f37095a411c2078503057626d41fe417f82fe0e8210dc5db03de060c8fd8f870202449c07b82e309d213cc0f4829904360e0a171d127085e00d41f3852b0ee20b8c22c842106ae2652171c03507ce0a8479b82691192156c1aa4269881e09a2150c07709ee09a62b288c28417017c01790eb078a00d41f385db043e07bc07b91270a46082c18687c50bfa0d7c1aa85590ab6268446484611e06263a105c3ad237e4b241e041fda2ca0b32051c66713b1027631d88768083427c020836480d7087c8dc404180d607f40208919065501060358499008101ae1058269077e01ac6668099080207f40928389026e04f420180b106d901ae190806b041607f41898f13082a2aec19590e90bfa0b9c2bc842b0652087c3a087e51e460674171900706ba100409b840280d70c840f7820b013601bc78482e70652087c2ef806b21d217ac215832b243a1f943f48f230f0a02740ce8291051a120417183a704a60e241b68161018d01ae1058f09065201ac171835525ee150c19585790812052c35a91c28113028c080833f229e0a8404483a5026a34c2044c0f7067e23bc09a834711f61a7c6a5400b8872002c09a81431c0a0ffc6fc400b867e11742c88439020202246888ab1156a34c407b81ef074a10c41eb87d70daa22e41ad813d119a127438a8383001510c655a8ab1067e1174477813d06b6127448684a7070610c4484443985f604d416043f787ee2dd2218c4e91aad01462c8817a80030004028405d800201721e0c001078110b60008776884b0004482442380022382210c0011501106e000920e883300047d2440d80022a42205c0011525100e0008bb2880300045db43fb800232321fcc00119cd0fce0008c8687db000454743e980022a1a1eac00115110996000826484cf000413343d3800233521e8c00119790f260008c9c878b000465c43c3800229f21dfc00117850ee60008c788767000463a43af800231c21d5c00118e50ea60008c648747000463343a1800231aa1cdc00119ad0e3e0008cca871300045da43818002322a1bfc00118fd0dc60008c8486df000463e436d80022ef21b3c00119890d960008bbe86c70004636435f800233421abc00115050d360008a7886930004651433d800231a219cc00119410cd60008c90865700045e4432980022f2a190c00117750c4e0008a3a86230004644430d800233aa184c00118ed0bee0008c6e85cf00045e342e380022f1216ec001197d0b6e0008cf485b3000464f42d5800233a2167c00119c10b360008c928587000464c42c18002325a15dc00119750ae60008c9a8563000466e42af80023392153c00119d90a660008cee8507000465a427b8002325213bc00119b109c60008cf084d70004653426980022ee2130c001195d09760008cac84b300046474255800232c2127c0011949092e0008ca8848f00046794245800232aa121c00119b508d60008a8c8467000453a422d80022a6a114c001152d088e0008a768437000454e421780022a2a10ac001150908460008cce841700045e041fd800228e20fdc00119bd07a60008a9883a7000467141c980022a520ddc00114e506de0008cb68363050474040d986de03620d1c69d16e2473c0be419f833e2ffc11c8d10833f067c5f6811f17b1067e11c81211a0106660008c97026631ba05bc001016d065600e87c88327000412080b6831f09146d9811f1aa9062649686d71255061e50d846d08de24aa059c00101650606047823482bf057c2034167936646d20b1c5dd2475057e2d2815909a9056e30c848f02b2171c26a4159891e2d920aac6b509c62694436840f1335052e3de87df242649ac0ce40c38d6a030a094c5f700d6126a088c5630aba18da078cf131c6a4112063c33323d21b12061d1d711320e847ae8669084902de059805d0f76008466d80b70026050c63740b780ba00840598cdb0026426c09e8c9680a3008402840b3804201740598cdb01e231ba059ccdb0166325c09e8328816732dc67080b31c063374270847f2196337c16f85792592004c0e6842b09a502ce642806782620ca202ec02100ba01460288cce80bb008466d8bc1028231ba028c02119b62f045428a89025e32140578e31028a031c0094021804201447858eb50a8e1cdc702405180423c2c010805100ba018e2a38bfe80bb04ec01080510166014403691a524ea004a028c05100ba0d5c0aa838480bb0144009896312d10146028808d07860a9c136808302c6059c39b828501fe2dd4776405192c61cdc0a540218042014402e806307a63ad2031c05d2592017414581cd0866)))) (q (q (q (ReplayFast.packedGroup 6 0x32c07085db005e010411285790f821cf47c185970a46016439a827907ba00241ef84090fe6191c39c87310ede3e3c0128f970cf619e43408145213e0f9c01c813b01e6050419e40f3804a0acc8bc81ef0e56015c14687a5061e096c1d840e1819601bc017804101c202f6038814505061f3c0a083a1016202f2070c0ff093202dc07085d901e6333404c8141028a047409d83a2823b0f2c09d8297059a4a2403640e180b2126405b80e10d6a19ec36a84b30af218040a5883d04f1038684f8499016e0384079c277204204ec13d40e1828a333404c814101c20d2412c833d016204c2070cccd0c0215e402c84990456438c39e87351f0609e42cb88350a460a6c1f183e72272005401c886880df126405b80e1005e010455d8e2d02820d8c09d83a3013201ba070c0e107a200bc0fd80410c0210540fd809901e5046609d804081c300bc02080e101e704ec1e440e1805e032c020909f04ba0f4c0fd80e11ef21cd43d881ef050a102c206803b1e120a9c0c2824708fe102427186b50282177425c83b302aa10fc4d783f107ea0522070c02f0082051426040dd8ce63ea2017c0cb005e03046a48499047a050a065c0e10196010416780dd13c60b6416a813d071d03860658041059e03847eb82d881c33e1c18480dd026a0e3a06ec0cb25920102065c0dd05aa032c7c383088197032c09982d881970b3c06580dd04360b5206ec0cb05ba04ec16c8e59059d032e06e827101e60b6407082d50282032a070c52f059d037607982d901c20e3c08c82cf0f820e6c39c87310392037428282d5028204bc18480b107010376167909f04c207bc11481c901ba104418490e9028203d416a81bf0a4210bc01e84ad0eaa45ea08cc0f305b23c2416740f381e60e6c0c1813b02420b541c08133072e0c22079c28500be00ec04d803b05b20b3c837813b05a90386070813905b1038609f830901c20b3c282814505a90386167876501bb0b6c01c8e2d04e21f04112873d0e763e0c7918f8707ca0b54023c42b008d03660ae81a081ab0bb417e81ff246d03262ef91aa80eb427c7f1827d083e1f4403a8019067502ce36b8926812702342a440678c720faa030c6671e4100fe24c803b00c237f406c403b80ce00ec01f8fe9008100fe033803f0126017c01d8128807f019c27f9045016600fc01d812f02820c4470183b2816700fc01d80b3019204bc1c040c9807602cc7019205061204fc1c740b380ce13fc059849102c213643e28399023102ce01f8093007602cc05ec12f06fd02ce03384ff0822175c2bc8025007e00ec1128f970cf602cc3e283fa8167019c01f82250f821cf47c18f050a4613fc20883e7007215e401285d71f2e19ec01d87c502560ee2049c11d00cf02cc01d8093013e00fc05e806706e1024e01f803b017a0dc40598093009d02ce01f803b016602f601f8499204602da059c371016604ac17d40b39322013e0978040807f00ec0648041007e013c28080bd007603240208485095a463420380230e06163405984d48193013c3e280bd009e13e405e8013200200ec09f82fa817b00ec02787c5048502ce2428fb320d61074619404f8076013c121803b09f6085406a845e809f00ec27f804f090a3f8c86480b305ca0bbc308802303d219743669059091206348ba40b389fe1214079404f8076013c1fc80b30076060c1f9841909223ce48119205075e0b541b38097027e0102059c03b009e0fe405e82d5012e0104864810b046a085c14b8239075d013e27f90e4807f090c0608ff1059d00ee80a804f007600fc12684851f16101c33686cd05ee05dc00a804d102e0f92027c03f039e02da01dc0c9007e00ec7ff80b6807700ec027862105e614040b48f81040a2444227403b809e03fc011803b0a0202cc88484171636087c5c840b3809e00ec280803f05ca0bc407f828503fe008c8848417172a2c6c5c881ef0bb6257a027c1690a02136c01f80c9016602dc242816b035e013c43880dd0632420a027c1af007603240b4803f016e3f9491080e12146094424285011fc2013c836878d003640b48f641af819205a401f80b7090a05ac2808fe109b60f342d1908309e205d2070c169007e032405b80b300761a741e3822f22fa38a444f837906e6080c48840c9811e1404209403b82d2140426d80b30076431c04780c902ea4b6c1de81a0807702cc2c181690a02136c01d824d1fc2427435f80e105960352070c41d01c2205c1798049035d093601f80b6816705a4280803f21be09348b980b2849b14040b490df007e320405b403fa3ba3ebc00d803f09223e3201fcfaf003a3f5401f823704fa19040478241002a37b44a1883f049900fe13e8641011e3ebc0b48049009a0c4c246844f05ce00fa189c27d0c82023c819803e85cf140474b42e38c661a9a0a9c153070900fe25a8ded0482399475c8c3b1d7a00fc71d87c1004a177c0f7873d0e721cec7968f830e623c8c12991ed007a015c07a846f1a96011c4bd4269918a158c465847304d221120a1cfbd09820fe409e81430792458c1d9428f81ee204211dc4070476123c8494249880a172c0ac84dc84470424847421b936e0b72105c2491bbd07f61ce8700839b06244974105934a268436b89a2819738b418440c1805e3ef40fd402f812e00bc85481b6805f025c2d8802f093202da017c0c100be) (ReplayFast.packedGroup 6 0x4841f9852b008900be112830a8033396400c402d80120d7c97b801f001200ec161802f042e08d4002803907ca10cc21d901f02420fca00fc009005a001411a821706ba0024020802d003e1c841af402d9f0e0012004c031081a00b40208009103e0f4a018c037005a010400480050032458c01881bb103e09ea018c019000a2d2c2f581b501aa00c41f3852b25e210ec2199163056a40d411d86a52592108a01bc02d0082006404b909f04c20d3440f824e805b00b400c80370246002201bc02d050a002406d835700320a1407f8499000a09bc08b402d805a00dc1e480090076001418383d2806f002401b80bd0076006411287c10e7a1cec7c18f23209e0014183800504ee011c97840378032017c109402d8306017c00c821300110016016802f009e00642f5800500de1834021898d006a18fc01b406fa24e013e00c802d005e0254078402d800a006401683af042e08d4157804f05aa007c07a804106be427c125813f06ce01bc1fc90e30e7a1ce43f98731013207bc04d854f037d026600c83c5199a026409982c2813715e400c84090266176c16185b91e121ad4186406f8bee451429a85a9002a0d541f88551052615f420e82eb0d1a07fa027c005005a4bdc1af402d801200b40028fe30282010401a898d07ca18fc2e74043800a040a00fcfbd00320b540bf83f8800b007c00280430032411428292f70156449c020813304f5010e002801f005b4bdc1b140058032010c0658499000a01047de817f224e1dc4206893a800b017c00c802d028e001402781330765013e00f802d0086001400c804f0c0201bc09983aa80df0064021801f005a001407b8101009e0ddc06581eb02660ee2027c01900be026c20a83550046155c1c640058032007c02180cb005a0e8c15c8101000a017c07a806f23f60f2419c86b50bb20ff4300804f01361eb442b4043805a010c13d406f805a051c00c40438196126400c8363026601047de817f07a500b6065802d0086427c1274043803214140c1801f082243a484f91fb009e0cf4070809f04a900b602180190a0a00b420890e900321414021806f0059027e07a84e70d6a1eb4781892880df104401184d6809f0fc41f78015107d00b60c18005005a0064282828306c6087402790e507a5013e00c85050af2176c7cb86771d6608e2021c9b70031007e2428fe3005d006600f802f00323fc4121401f8032090c158801f059e030402780af0186033417d80cf03a61ad4021809f01ea01bc27380df062e059a06fc89310ae129c1bd81970f05033e00c8243015e1a6402785071d6601ba066c0c3003210dc12140c3a28a02be00f82cf018201040fd804f004a0ac400c8243042a0f5402181b7013e0b7c8a582250e7a3e0c782852320aa0bec09f80130422148441781d30c0a030a021c01f059e013c06080410032090c0578013027e0bec0968042815f0064121804f07aa1684037c01904863e1c00f82cf0182106c020404f8032090c02781b7015e004c03780df06e101be085806e815f007c16780c1058204e4020404f803e0b3c06082c100824a1c02781fb0032090c164806f803e0b3c06082c1008204841b8404f803e0b3c0608041044a00948a5873d1f063c142918019048641540cc404383160dc200fc01904860764108401981da010400c813b0581006600c8009048200ec021815103a500660768041009e002410a83d5186a162c13782311fd6267c0748371041e007c00c81b3024e033c17d404f8026013c09e82c0809f002412080130086074c01d8151001205140ab80408087013c0218fd104d5010e004824103f601bc0db821f03de177c0278043058200ec15884e325920334009406f809e010c80982c0809f01bc027837080df002410a806f00860b0401d86d50932046417d850b015e0ac42718009048207ec33d8041028a004c94483310d9e04740db809f044a21cc448889305c63f34447411d80860b040048241028a004c36a84990c7904660768141008103b6004821500df207c1084043823207840c188fe805f00bc0048243042a0f542148210805f00ec00480cb008601bc1e282c3005e1f1484f83f9061a092c04b85db075a087c0f780411e523ee2037c0430076002406584f71f0e439484f810120de01dc04d92e502fe148c2b283d10c1209740f78268808700240218d4307f208d40a740438076002406580970af201040128d43058603dc30087c5213e331c186824b0bb208ac8718f970e7a0d7c33b8f830b2e148c1f383e3002a00e41f88101098e1d6c0e6402f80763ef424d4009808600bc02080090276427c0704043819601bc017804104be00bc0208009008604ec07640f38d0214942cd40ed81da0ac414c82b920420aea076c03b05821f1419c40438012032c0378579005e010401287c1044a176c0a28f970e7a1ce433d8f831f1e1dbc398859701e60474159917903de0a3412d80ed008606f4003805701ee1f0439e8f8f0bb645e40f787390e62009402b830f044a0a3412d85790ede0acc0798f970cf605141d887a901de1d4a021c0250276010a076c3e907da1f141164043860a0ec43d487a50f16461402183ed007608ca021c753008603b208ec06f0196176c0178041044a15e40128f970cf6002484f826b048a1f1412a40f384ae07b414640e1848a00ec12c400980de)) (q (ReplayFast.packedGroup 6 0x18342aa806f81c623c2023c5db1191007e00283e307ce00540048085003e4524051808f213e00e40378047086a10bc03b81011dfa02bc15b80910696101a057cfa905e60bbc946817c80ef0bf405740478c964ad4172804701221e82037c005003e0f9c00a8009010a028c047803907c6022c03792b50c6a011c071843c80df001400f80a3011e0f8c1f380150012021401c8101011600142878ecf02da01762be891e809324a40598342803f00141f380390146022c00f83e300a610bc21a805d00ee3ffc32880232039002600280a300a601ec00491fb009245d40ac86ba809300248fd83e30146012403780c3081e128c91880c081870014024806f01460f9c047803902020f8c22584110b1a044448f406f801247ec1f180a300a61f2c0608023081e01bc17481dd256a15c2037c00907c6427c03780af801a0bb40ff864e80df10d421784b0809300141f18009086a10bc89891e1064d0026002800d07ce00e41f1909f0146023c029860d01860024207850f00921f2c0f2913100de1d6c17581ff0ae90126006856f0ad6077432d81fe8013001406183e700720f8c2d5860d014601ec00b909f011e022c029876521ca104401180090c6a02bc203820d24023b3a004cecf000a0034011917f0b56183403d8101099e0454321863b123e15f41c38049040600241a940c3800a0f9c01c80a30116007a060c56f0ad60c9495a40a387ce263401c80a320de007a051c00508262aec1f184150bfa028c1f380150102008c01c8017131a030428784a3080e024410682ff02360b42060c005010201fc2828e6f0322088c203820d040a0dd43c840bd82b6435c00f4009801a0022057c41f20fe10f2055c4330876037486b405380a64112037c00500de0f8a04fc00d05d20bd41ec4083800a0e7c0fe808280a700144a883e30b1602ac28185ef080e107c1f3803900a610f43088005001a027c03a40ab800a027c055840f07ce0f8c00a80390102171420384a30212143c737908e81570f8c04f80af0156143a057c005013e023c87b87011fe5027e0028951013e05bc27b801e8153001485a8084813f26341f383e3082200e40118939003d02367ea800480c7202403186ed0dc21bec508406380c61ba437a8a3680c7283436d8a0e8093001403d9176805b003497040218db20622006c00d011a0082006c02d011a018c6a58049001a08e2031c02d00c602667c380b6811b001439b808c81271c74002408d805a01f402480b700be00347c3819e80fb202c00240638126001202ec4f7090a057a024c005068200147858c3b000a1cdc031404785d64122006c005050a00b407f800d055a478c02e800500fa00360068021a1520232006c005226200140108047001a01242fc928302da11342be860f0c32026493b86a88093001413680488133011c016800d0a2612a2024c005001a1f9c023802d0a26025c010828501fe0124488844d0afa05c4776809b0aa2227404f80990951027e010802d012e088204cc6190c1e011c35480992279026e95980048133183c1b490d4809f219437e804f0dea1bb4503404f8dfa282437d8a3080430034002802d009e008204bc3f70009013e002804f0bda3fcc0238f55012e0a746cc40978a92001204ac79b088d023601680951bf1013e002802d008e13ac288828501fe02dc2d8824104e617b42e98049009e0c6c04c808d21f2025a046c005008e00b405b824104e617b402780990a2213ac14280ff0ba6012418d808d0b6203dc0778aef15e638147068e090cf6275c501842d03ae076c4cc85611445025e49188e3121223cc04b892681330b8c33280a8812f0df41a886f30135023618180f9020e242418288f2809f0014142802d01fe02dc2f682730ba60124120804709d6144402788650912034c8768665089a44bc353863b08a5013e002802d016e011c76c8e0d02763af48ae8c4e808f0014142802d01fe1b54006804f011a02dc28685b1048209cc2f885d30092025c04c80af017a0eec7d586c31dda011c15483030cb6027c392845107b61abc2348625018228044ea8a2506fa075c13185e081830edc50e8457142d02f600281f70096079a057c6bd015316242e8409f8fa2153432d856d054a1c9204dc5e10fee1ff43ba87ff04ca0b840fa4099805a023461a80b6812f4a0470284e11c0d0236854802d011a02562a38004811b001413680050916013c0168df9080e3c2c5ff8f8715ea0a1407f8049122205c40468091886a0e2a046cd1103461a12037c57d226101a68988004809f0014016808d02ba0f3c1da80210a0e0682024c00505d60bdc0b682c6808f00147f782c680870014024816d00fd0106002801f0116010403f8015221d0106002801f0116443c00a808100d20104262905c80830014820801f8076007c7674037800a3f8c82285eb09863fca018c80b17f900b61a08004803f0014811801f03f202a428c401f800a1244203817324da137412484fd07322d4200cc175089d0036002801f00320124026803b001a124401088c7102e4ada006c00502e6003200fc005092205cc7da81f9003e021400a870a803f09b40024019800a49bc9198273012202da006c09110010026113800c800b00247168004801300147c38009005a0d7c00f83f905aa001401c83e70a4600bc1e2801905864bc421d8433042e) (ReplayFast.packedGroup 6 0x3dc00f81ef030600242ac855b005a00dc08088cb005e11b422588be806f003400280090ab615643e2800701ee00a424c80110a6a14ac0c1803925e2112c0178ea10aaa0ad403a402f91821184465402d801a0014004855b0ab2427c2fe80d50f8a1d9436a800701ee007c0f78029093214e4295913123c200b401c92f108660a5c07384c91e06018480e86731222232c466840711760804313866f116e0dac467402d800a44c400380f703060024080833711960f8423688be80570014014801f0022002429a85390a56427c0038183182e291c0158c1b0bfa04f4606802d10164acc8988c190ab204945f280b1008a040420e8036805b004484f8c0e805700140148007213e004407b80090a6a305c24c801f0a721b541d685df0cf621dc01585572566303a015c00d000e060c20a892d021a2822014c005003e004400485350a7214ac84f8007030600ac0148a49182e291c609907f1f0e47ec20381011836177c0298c0e80530014015801f0022001c004852303de00bc10f802d25e23e1c07b80290192315c2fe87c5187a202c959913118aa156c7818046805b001400f81ef005e087c0158011000e060c004852301ee040401480c9005a315c52d85fd187a202c9599131066e31542ac83e1006f176c0c3402d800a001c00f81ef043e0024291801101ee00a40648183020247ec016880b188900b68fd801f043e00440048535006e177c0164037a3f60024291801f03de00a400885390a56001c14883ad14da29ac83f840701220194622402980521df43bf87690d5500be002802b003e00440048535000e060c6298f8723f603dc0808c6109e60a8462c8c4110164acc62f81850ab6155c0b1402b801214d40038183005600bc9788f8717362e7409c8073098100be01580090a6a001c4a48005001214d400381830202007c29c852b213e47ec01780371652394c5958e5520fe17742038e4100a74acc2ac85570122061a01bc0090a6a001c0c18609004a007c29181ef043a3ee4018c73d23821ce2017c005001214d4003880b055500ae002801f213e001c00485230056202c01780f7102204cc690402f800a427c015880b003e002400385231f0e0a3c71e402b8012148c00f802f213e001c0158f87051e3942015c01f0012148c017909f000e060c4ba8811026634aa00fc00d0022001c00f851f23f600c4015800d014d00c6006801f0a3e47ec0088007006200dc09d8c1e806f00347334031801a01c400f851f25e210cc8fd8011001214e42958007008a00c461181211b2100c6006813b024a2f9a00fc031003e1b5400880070306014c822850f000e004400f8031006e014e006810f185100c6006801f1f0e0044003803103c630a2018c00d00e2002429c852b213e17ac06a88a0803f003400880090a6a427c0038523003e00c47c38053184e04cc69b4053801a001c00485230022427c0298535003e00c47c38bd3026a1f3c295853900e2293483f840701220f9400b90fb023e2f9a029c00d0bb215e40048523213e14d4008801f00623e1c003806d0e7a3e0c2cb822b00a501b600690e300a704cc68e4031801a308c73e80fb1c4d007e003813b001a001400384990022002429a8523184e484c3f28f23024a2f9c00f842b033a0b146fe8c24803f00340088499000e4bc41624011a0960012003c005000e023c79b8005000e023c78980050062001c01d808f22e614240418009052a4144008909f0a7215942ab88772566014c00f8c4080a700348048c1e803f310c61f8c3d188a19ec0a58831003d00c629a8008800f0014003801100a6022c0184007801a0014029808b0022301c5fc80090a46427c29a8bf7180a00a40f785db043e3c145fe87e325661cc431685590ab6155c0e089a1000e11e40df4065800a002495990e90ab62322029cf37000a002420a855700a5006600280190389014e9598bfd0023001400485230022014c01d808f213e14d478982950aca158c2ab92b3038a01640f78e41005e390a02cc86708c221aa029c053001214d46ff80090a6a014c008909f1baa148c02c8609102101660028009226214d458185390a564bc47c3841d1c2201140364053800a00440e880250012148c3e0802f0e7a1dbc84f8053160e2c246eb81ef102207044ba81a51c0200e4959913106ba039a029c005213e202c6e6800d000a427c2f580d51016002429580110f821cf43b781d1004a148c0f78811038203d40d28aeb04fa343c05592f080230014029808f000a00345718ae7004a016400485231bba427c29a880b256644c46e48de51bce150c2ab843f0456438c2bc84110e7a1cd439f84df1f061dbc0d485970b36176428f87c523f6378c6f08409028216cc34180f30cf200441ee86070382070c39481f12301014e7898053000a003400484150aae4acc6ee4053800a003400480530a6a10542ab92b31cd5014e002800d00e200240298b4920a239fc0a281410f9e34e409792f11206365a029c005001a164401d80090a4614e4784841520a2147c041855710ee4acc7338005001a00ec02c92130fbe04bc00f8b411b260604032401f8cf6476c35a8840802b457c0024009800a0034051808f0116014c84f83e707c6005401c8009010a007c3e291fb0bfa4524306913108ee195c32d843d00ee15bc03781fe80ef001421e91492262))) (q (q (ReplayFast.packedGroup 6 0x182019c1ad046e021a006c00d0309004600885d70dca0252013c96712d90016003800b000a02dc046801d0121009600580b6800b3cdc005800500e601c40138039026e2ffc016833312960092013c00b00e201cc0028033043205047dc806d0e7a19ec7c191d100a20ccc0134033801600ca002c00b000a3ef4019c23f00e50016005804d00021b5476a80b11e6e311c09f8013000a01bc76b807124b601fc7028ed300b61ad43658898800b002c36a804d1e6e311c09f801317162e1c000808300e2496c03f80431c0a0c0428580048053002c0c9402781c20242012c02d006d008e00589608033002c623867b1895005e17682f900b1004600880950dea1ba451a4011812a282c36d8a08801b0e7c7aa807a8017001c00680170002000c0808009001601dc00888470116009400980ad00fe43ec0498c3b044a02d2008c00b001a01dc00b80ad0916004402990fb0036417403c4011801a002c03b80090002040400881c710890046006800b213e000c0f78c1101c604cc00c400b801a00240008101000600d48b38013002206ac6a4800b004607bc07181350031002e00680171e6e3524008803522ce004c00080891c12373c00591268047004c00b88b9069e0d6c1a388bd119a22ec030829f04121b547ff80ca802300d48b38001213a14ec019400da13e001c01d8023001a02ac0018027007200640f78f2d04a600a4008803d00d1009e003803b004600340558003004e07bc6088e470f821cf471d87f30022026c034807d0a8600f472582530812479a013c0070076008c00680ab0006009c6248c111876087c008809b00d2150c01e8253051a1dec03e87b30226313201ec03b00ea0214067402781ea009c003803b0046003400182250f821cf439c8f8f0e620a3402b8253007a029c11c4023802e001c03680ab189600ec75c80690fce028c11c4017800e3ef400b80010202017400480770bea428c289884b065e381c2738e0c802f017401185f7002e0334014401780d6028c00b85a880d73ef411c805d0bee30ec02e80230199017638385a700d61c4402e406b81ca004c7de80df0d32017418d90a305a601ac627813f006101ae1208003040e0e9c76e806b1c8e17744f040e58822037e2528f1e80bb428c02e85350ae9017615f853507c644642b584a703be011c175832300b9037617282ef00b1036600380b681ab0c7c08340d1805e3eea067c0e50e09008633b8020819b0f2c0b240c7893206c2012c025000502ee0328cd2815f00040c740ad8002067a04cc02d018d025e12080de811719fc001407380022252038c00102a50036006800280b700b402d406d80023562035c0011aad01460008d5a809b00046aa403980022f62018c0011ab900a60008d4a80330004691400f811a0d84066400980020342001c0070012001c001806d001e01ac0458019000201c43428007000601b400780cf00d5002600480b6801f001c001806d015600640038001024e01c2004c0070011000e0038003001301f40264003800e02dc0038003000201c4099801880070354003804c80033e1c0148031000221346fc4001805200c461d80011c763e1c75a814510fe004a000c029007200c461d804d00762dcc04b81ef1f0e000475a80090b62037c75c800f028a000c79680130a46094c0cd812f1b5200b43624031815e00a46fc92c900263e1c846402980fa0262012c1d117fd002612080008007438c39e876f0456009405d8031000603ac15e9245001201ac0978072801308ac3b581a721c61cf43b78003004a00c47c78f830b2200ec06e859d22f20a3405682a306fa1de41334007800e00a409d8008800b0364002403f807e0012006c00d00a1038e006820a81c306540024089801a0222007c00d001d037e006815081bb00340bd40db801a3d8a06ac3ff0009033e8928004819b1f2400240b981720012065c00d01f903261408004818706e400240c183aa001205ecf93000902ce00683868163003479940afa55e0012055c1f30009029e74f8004814b4a8400240a38f1a0012048cf910009023e84480048117478c002408784ea0012042d0af0009020e13f800481033fcc002407fa0d2001203dc7e1000901e6040800480ef00340524075810a0012025c04b000901ce0068e7080e30034698406f801a1812036c00d1bbd01ae0068d8e80cb09f40024061801a0f5a02cc00d07b1014e0068250809b00347324047801a07fa022c08f000901060438004806f01fc002402f82e60012016c15d000900ae03c8004803f01ec0024019801a3082008c04d000900260028029093200242958007030600b400892b32262155c208850f008200e497882cb06b100460168011188a00340148499005e01049788433001214e429a802d10ee001c00f802b03de004484f8523003203540358a63203a08ea00cc0290932010497884330012158c2b28037081e006402c4037801215942b180230052126402092f1000e13bc008852b017a19344b6402f801214e401484990a6a00b443b800709de007c01581ef0022060c2878c45082241142b18565030a25b2016c00d000a00a4003802b0022002484f85fd01aa00b4959802f006e294409e8125185a240c5f54037800a00ac01692b30052001c00882d6805f0014015802d2566001c014801125e20b5a016c7c5000e) (ReplayFast.packedGroup 5 0x340c6909f008e012c0ee8074801b1b540018017013e0184004831d0166037401980468007002c00381930daa001c001800f00120034037855f00220054005805f0daa004a006c009001a159c1f18009064a1b5495a4013803601c2008c05f00a1000e00480030ace1594006c013009d000e0038003000a1b544c68019189601dc2ef800d003a0044513401d8daa01bc03e8c3a8027001c36a80118016145401d850a801f001c005800f00e6002c00280410515003e00980110046003a009c00b0022003c00286d5008a143a008c00f000e002c01d9112801f003c06186d50ee60342007c00b001e002436a80111eaa001c0008051002613ac1a2803503961f6a008c00900c615a4008400f80160074002400d801600140208045007631242718c468013002c00286d5001a002401d8045008202dc285800f00c63d5400f802d00f5006e016803b0035007e00580708037016c00d400f80160014004818d008a02dc007800b000a002400ec045008201ca00dcf550d961b3c08a801b0191002600e800d000a007c0048021004e269c37d86f91332103c4d14027800a1bbc37986f5029a2682010c00d000a26044c186eb0dda25fc207897c8013000400f801d001a002408088cd11961bbc45e401f80161b5400f80070a29007e00e800700160014000800300ee02dc08081ef011e038c72283ad084d007600f801d0daa02cc00680d5004200ac0824021801a008402a80270dd61b644d44027801a27a2010c021126a1b7c49840218dd61b64499401f803e1b541c9803700c100760028021003e103c2eb86d501660184006803d004e035400e802e807b1b541c98037801e035a00ec055006d003e05e801d001d00de01b89350dda24ca01bc6db0dc224c2017c055009100ae02a81cc8043001401b8d4900ed007e00586d5000a00ac266802b005e1b5406d831f001a007c01e88cf0042233201ec0070011007e015800d00aa00bc36a80db063e001400f81cd007a0a24001403d91ce23a436b88ea805f1b54265839e80571b5406d831f062a00340158055000a007c017892711c623cc49280bf0dae1bac46a89290142248a017c005003e00bc49888e90dee1b844968935014223741438002805f001437886db0dda24ac473893311f2028405f88da8057003401386d50722036c18f80b3005600bc1cf402b865a05f2006c0070daa00ac006803d004900ae0028043003e00ac01c8fe30b161344054855d0ba9010e36a8043009a3d5403d803880a301dc002404d8086001c00580b70d923f8c05280c1072a19642cf4043807200f6040855d002900e600580d8806f001436a8077047a)) (q (ReplayFast.packedGroup 3 0x496a001c00b0326002c05b8003001a032c00280110bd238340188c4f023e04f40628dba801b000c0658005004a17a400740058006002c0024009801200340094011800600ec00840138016000c01d80b70023025c62780b91d7900360058003001200ec00680b7012e003e0a08030801b000c005803b000b001476c4009800e002470380030016383405d80b68013000c00584b31c1a001604b80b68007001c005800500061b5401486ac800b001c01c800900160014006804100ca0264038400d8016000c36a824101a6014480d81788013002c01d8003000a1b5403b8fbd006a21dc04e8066800700140048003063a) (q (ReplayFast.packedGroup 1 0x2c00180010012001401f8c46800b002c05b800b000a000c01d9023051500160058009203602ba000c00b000600ec0008005018e3812002c00b0002) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29619 : (runProg 6 (evenMask 217) (s29619,get4 s29619 0) p29619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h36 h38 h44 h68 h85 h98 h102 h103 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1069 85),Z5735,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1885 37),Z6940,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2904 116),(R Z7459 u35 35),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4852 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1194,(R Z6134 u35 35),Z1194,Z1194⟩,⟨(R u37 Z2285 37),Z7057,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,Z7677,Z3175,Z3175⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4996,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1393 91),Z6331,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2471,(R Z7180 u40 40),Z2471,Z2471⟩,Z3286⟩,⟨⟨Z775,Z5370,Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z6596 u35 35),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),(R Z7311 u35 35),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3548⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3890,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1109,Z5832,Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z6974 u40 40),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7501,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z403,Z4921,Z403,Z403⟩,⟨Z1244,Z6174,Z1244,Z1244⟩,⟨(R Z2350 u38 38),Z7081,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3202,Z7718,Z3202,Z3202⟩⟩,⟨⟨(R u14 Z673 14),Z5034,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1427 91),Z6377,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2537 u97 97),(R Z7206 u35 35),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3314⟩,⟨⟨(R Z827 u78 78),Z5412,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1606,Z6668,Z1606,Z1606⟩,⟨Z2792,Z7348,Z2792,Z2792⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4731,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u85 Z1131 85),Z6040,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2171 44),(R Z7006 u35 35),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2981 121),(R Z7536 u35 35),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z478 14),Z4944,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1324,Z6236,Z1324,Z1324⟩,⟨Z2409,(R Z7119 u35 35),Z2409,Z2409⟩,⟨Z3245,(R Z7784 u35 35),Z3245,Z3245⟩⟩,⟨⟨(R u14 Z689 14),Z5240,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1501,Z6476,Z1501,Z1501⟩,⟨(R u98 Z2587 98),Z7242,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3382⟩,⟨⟨Z906,Z5490,Z906,Z906⟩,⟨Z1644,(R Z6893 u40 40),Z1644,Z1644⟩,⟨Z2832,Z7387,Z2832,Z2832⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4783 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1168,Z6082,Z1168,Z1168⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7035,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z3112 57),Z7641,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4967,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z6296,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2436 44),(R Z7150 u40 40),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3270,(R Z7815 u40 40),Z3270,Z3270⟩⟩,⟨⟨Z754,Z5327,Z754,Z754⟩,⟨Z1528,Z6516,Z1528,Z1528⟩,⟨(R u116 Z2682 116),Z7281,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3470⟩,⟨⟨(R u91 Z973 91),Z5604,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1758 98),Z6916,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7428,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1077 85),Z5748,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1972 37),Z6945,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7465 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z382,(R Z4857 u8 8),Z382,Z382⟩,⟨Z1208,(R Z6140 u40 40),Z1208,Z1208⟩,⟨(R u101 Z2310 101),Z7065,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,Z7686,Z3187,Z3187⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z5005,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1397 27),Z6344,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2481,Z7188,Z2481,Z2481⟩,Z3298⟩,⟨⟨Z808,Z5383,Z808,Z808⟩,⟨(R u27 Z1570 27),(R Z6607 u40 40),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2740 101),Z7318,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4261,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5849,Z1113,Z1113⟩,⟨(R Z2112 u97 97),Z6980,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2950 57),Z7509,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4930,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1249,Z6188,Z1249,Z1249⟩,⟨(R Z2376 u102 102),Z7089,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3206,Z7724,Z3206,Z3206⟩⟩,⟨⟨(R u14 Z677 14),Z5041,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨(R u116 Z2568 116),Z7212,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3339⟩,⟨⟨(R u1 Z840 1),Z5416,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1622,Z6682,Z1622,Z1622⟩,⟨(R Z2802 u102 102),(R (R Z7362 u35 35) u40 40),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4740 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z6048,Z1138,Z1138⟩,⟨Z2214,(R Z7011 u40 40),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7543 u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z499,Z4948,Z499,Z499⟩,⟨Z1331,Z6248,Z1331,Z1331⟩,⟨Z2415,Z7125,Z2415,Z2415⟩,⟨Z3257,(R Z7789 u35 35),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z696 14),Z5252,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1507,Z6488,Z1507,Z1507⟩,⟨(R u116 Z2621 116),Z7247,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3388⟩,⟨⟨Z922,Z5506,Z922,Z922⟩,⟨Z1649,Z6899,Z1649,Z1649⟩,⟨Z2841,Z7399,Z2841,Z2841⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z4792 u8 8),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u85 Z1175 85),Z6096,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2235 44),Z7039,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3137 121),(R Z7655 u35 35),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z560,Z4977,Z560,Z560⟩,⟨(R u91 Z1380 91),Z6306,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2442 44),Z7161,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3274,Z7840,Z3274,Z3274⟩⟩,⟨⟨Z759,Z5345,Z759,Z759⟩,⟨Z1535,Z6528,Z1535,Z1535⟩,⟨(R u116 Z2691 116),Z7293,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3489⟩,⟨⟨Z989,Z5636,Z989,Z989⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6921,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u116 Z2890 116),Z7433,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5752,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z6951 u40 40),(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2934 121),Z7476,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z389,(R Z4887 u8 8),Z389,Z389⟩,⟨(R Z1227 u8 8),Z6158,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2317 101),Z7070,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,(R Z7702 u35 35),Z3194,Z3194⟩⟩,⟨⟨Z644,Z5022,Z644,Z644⟩,⟨(R u27 Z1401 27),Z6356,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2485,(R Z7194 u40 40),Z2485,Z2485⟩,Z3303⟩,⟨⟨Z813,Z5394,Z813,Z813⟩,⟨(R u91 Z1585 91),(R Z6618 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,Z7337,Z2753,Z2753⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4305,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1123 85),Z5869,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2150,Z6986,Z2150,Z2150⟩,⟨(R u57 Z2955 57),(R Z7514 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4934,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6202 u40 40),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7094,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3210,Z7731,Z3210,Z3210⟩⟩,⟨⟨(R u14 Z681 14),Z5054,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1476,Z6450,Z1476,Z1476⟩,⟨(R u98 Z2577 98),(R Z7230 u40 40),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3353⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5441,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1629,Z6710,Z1629,Z1629⟩,⟨Z2806,(R Z7368 u35 35),Z2806,Z2806⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4747 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,(R Z6066 u35 35),Z1147,Z1147⟩,⟨(R Z2221 u108 108),Z7022,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7555,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z509,Z4953,Z509,Z509⟩,⟨Z1350,(R Z6262 u40 40),Z1350,Z1350⟩,⟨Z2424,(R Z7139 u35 35),Z2424,Z2424⟩,⟨Z3262,(R Z7796 u35 35),Z3262,Z3262⟩⟩,⟨⟨Z733,Z5292,Z733,Z733⟩,⟨Z1513,(R Z6500 u35 35),Z1513,Z1513⟩,⟨(R u116 Z2630 116),(R Z7262 u35 35),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3417⟩,⟨⟨Z932,Z5525,Z932,Z932⟩,⟨Z1653,Z6903,Z1653,Z1653⟩,⟨(R Z2856 u103 103),Z7405,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3763⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4802 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,Z6108,Z1183,Z1183⟩,⟨(R u44 Z2239 44),Z7047,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3144 121),(R Z7661 u40 40),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u4 Z576 4),Z4983,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1384 91),(R Z6318 u40 40),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2451,Z7170,Z2451,Z2451⟩,Z3278⟩,⟨⟨Z764,Z5352,Z764,Z764⟩,⟨Z1548,Z6532,Z1548,Z1548⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7299 u40 40),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3496⟩,⟨⟨(R u4 Z1003 4),Z5687,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6927,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2894,Z7439,Z2894,Z2894⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5799,Z1095,Z1095⟩,⟨(R (R Z2063 u100 100) u102 102),Z6957,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u121 Z2940 121),Z7481,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z399,(R Z4900 u8 8),Z399,Z399⟩,⟨Z1237,Z6166,Z1237,Z1237⟩,⟨Z2329,Z7076,Z2329,Z2329⟩,⟨Z3198,(R Z7707 u40 40),Z3198,Z3198⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5029,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1423 91),(R Z6369 u40 40),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2511,Z7200,Z2511,Z2511⟩,Z3308⟩,⟨⟨Z823,Z5401,Z823,Z823⟩,⟨(R u91 Z1592 91),(R Z6626 u40 40),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),Z7342,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3578⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4527,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u85 Z1127 85),Z6030,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2162,Z6991,Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z7521,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z455,Z4939,Z455,Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6224,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2403,Z7112,Z2403,Z2403⟩,⟨Z3233,(R (R Z7773 u35 35) u40 40),Z3233,Z3233⟩⟩,⟨⟨(R u14 Z685 14),Z5205,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u85 Z1487 85),(R Z6462 u40 40),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7236,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3375⟩,⟨⟨Z894,Z5462,Z894,Z894⟩,⟨Z1635,Z6887,Z1635,Z1635⟩,⟨Z2827,(R Z7375 u40 40),Z2827,Z2827⟩,Z3699⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4773 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,Z6077,Z1156,Z1156⟩,⟨(R u44 Z2227 44),Z7028,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u116 Z3093 116),(R Z7635 u40 40),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z534,Z4962,Z534,Z534⟩,⟨Z1356,Z6282,Z1356,Z1356⟩,⟨(R Z2432 u103 103),(R Z7144 u35 35),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3266,(R Z7807 u40 40),Z3266,Z3266⟩⟩,⟨⟨Z747,Z5300,Z747,Z747⟩,⟨Z1518,(R Z6504 u40 40),Z1518,Z1518⟩,⟨(R u116 Z2675 116),(R Z7269 u40 40),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3452⟩,⟨⟨(R u27 Z945 27),Z5587,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1657,(R Z6909 u40 40),Z1657,Z1657⟩,⟨Z2861,Z7410,Z2861,Z2861⟩,Z3786⟩⟩,⟨⟨⟨Z331,(R Z4827 u8 8),Z331,Z331⟩,⟨(R u85 Z1188 85),Z6114,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7052,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3166,(R Z7666 u40 40),Z3166,Z3166⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z4988,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨(R u91 Z1389 91),Z6326,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,Z7174,Z2464,Z2464⟩,Z3282⟩,⟨⟨Z771,Z5362,Z771,Z771⟩,⟨(R Z1552 u78 78),(R Z6580 u35 35),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u37 Z2703 37),Z7305,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3540⟩,⟨⟨(R u116 Z1028 116),Z5695,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1879 37),Z6934,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2898 116),(R (R Z7453 u35 35) u40 40),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1070 85),Z5736,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6941,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2905,(R Z7460 u35 35),Z2905,Z2905⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4854 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1199,(R Z6136 u35 35),Z1199,Z1199⟩,⟨(R u37 Z2291 37),(R Z7059 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7679,Z3178,Z3178⟩⟩,⟨⟨(R Z614 u108 108),Z4997,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1394,Z6338,Z1394,Z1394⟩,⟨Z2475,Z7182,Z2475,Z2475⟩,Z3292⟩,⟨⟨Z777,Z5371,Z777,Z777⟩,⟨(R u27 Z1564 27),(R Z6598 u35 35),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),(R Z7312 u40 40),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩⟩,⟨⟨⟨Z35,(R Z3987 u8 8),Z35,Z35⟩,⟨Z1110,Z5845,Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z6976,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),(R Z7503 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z404 u68 68),Z4924,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1245,Z6177,Z1245,Z1245⟩,⟨Z2356,Z7084,Z2356,Z2356⟩,⟨Z3203,Z7720,Z3203,Z3203⟩⟩,⟨⟨(R u14 Z674 14),Z5038,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1428 91),Z6378,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R Z7207 u40 40),Z2541,Z2541⟩,Z3315⟩,⟨⟨(R Z829 u78 78),Z5413,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1614,Z6670,Z1614,Z1614⟩,⟨Z2794,Z7350,Z2794,Z2794⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4734 u8 8),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R u44 Z2177 44),(R Z7007 u35 35),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2982 121),(R Z7537 u35 35),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z483,Z4945,Z483,Z483⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨Z2411,(R Z7120 u40 40),Z2411,Z2411⟩,⟨Z3246,(R Z7785 u35 35),Z3246,Z3246⟩⟩,⟨⟨(R u14 Z690 14),Z5241,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u14 Z1503 14),Z6482,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2594,Z7243,Z2594,Z2594⟩,Z3384⟩,⟨⟨Z908,Z5491,Z908,Z908⟩,⟨Z1646,Z6895,Z1646,Z1646⟩,⟨Z2834,Z7390,Z2834,Z2834⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z4784 u8 8),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R Z1170 u21 21),Z6090,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7036,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z3118 57),Z7642,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4972,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z6301,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,(R Z7151 u40 40),Z2438,Z2438⟩,⟨Z3271,(R Z7816 u40 40),Z3271,Z3271⟩⟩,⟨⟨Z755,Z5333,Z755,Z755⟩,⟨Z1530,Z6522,Z1530,Z1530⟩,⟨(R u116 Z2684 116),Z7285,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3472⟩,⟨⟨(R u91 Z979 91),Z5606,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6917,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u116 Z2886 116),Z7429,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1079 85),Z5749,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1973 37),Z6947,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R Z7466 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z383,(R Z4858 u8 8),Z383,Z383⟩,⟨Z1210,Z6146,Z1210,Z1210⟩,⟨(R u101 Z2311 101),Z7066,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,(R (R Z7697 u35 35) u40 40),Z3188,Z3188⟩⟩,⟨⟨Z618,Z5008,Z618,Z618⟩,⟨(R u27 Z1398 27),Z6346,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2482 u108 108),Z7190,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3299⟩,⟨⟨Z810,Z5387,Z810,Z810⟩,⟨(R u27 Z1572 27),(R Z6608 u40 40),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7332,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5850,Z1114,Z1114⟩,⟨Z2117,Z6981,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7510,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4931,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1251,Z6190,Z1251,Z1251⟩,⟨(R (R Z2377 u78 78) u102 102),Z7090,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3207,Z7725,Z3207,Z3207⟩⟩,⟨⟨(R u14 Z678 14),Z5051,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1469 u21 21),Z6392,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7213,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z5417,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1623,Z6702,Z1623,Z1623⟩,⟨(R Z2803 u102 102),(R Z7364 u35 35),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4744 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z6054,Z1139,Z1139⟩,⟨(R Z2217 u108 108),(R Z7013 u40 40),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7544 u40 40),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z501,Z4949,Z501,Z501⟩,⟨Z1344,Z6250,Z1344,Z1344⟩,⟨Z2418,Z7126,Z2418,Z2418⟩,⟨Z3258,(R Z7790 u35 35),Z3258,Z3258⟩⟩,⟨⟨Z724,Z5255,Z724,Z724⟩,⟨(R u14 Z1508 14),Z6490,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u116 Z2623 116),(R (R Z7257 u35 35) u40 40),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3390⟩,⟨⟨Z924,Z5507,Z924,Z924⟩,⟨Z1650,Z6900,Z1650,Z1650⟩,⟨Z2847,Z7400,Z2847,Z2847⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z4796 u8 8),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u85 Z1176 85),Z6098,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2236 44),Z7041,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3138 121),(R Z7657 u35 35),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z565,Z4978,Z565,Z565⟩,⟨(R u91 Z1381 91),(R Z6314 u35 35),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,Z7162,Z2445,Z2445⟩,⟨Z3275,Z7848,Z3275,Z3275⟩⟩,⟨⟨Z760,Z5349,Z760,Z760⟩,⟨Z1537,Z6529,Z1537,Z1537⟩,⟨(R u116 (R Z2694 u100 100) 116),Z7295,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3491⟩,⟨⟨(R u4 Z992 4),Z5637,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6923 u35 35),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2891 116),(R Z7435 u35 35),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5789,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),Z6953,(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2935 121),Z7477,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z393,(R Z4888 u8 8),Z393,Z393⟩,⟨Z1233,Z6160,Z1233,Z1233⟩,⟨(R u101 Z2320 101),Z7071,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3195,(R Z7703 u35 35),Z3195,Z3195⟩⟩,⟨⟨Z660,Z5025,Z660,Z660⟩,⟨(R u27 Z1404 27),Z6358,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2486 u108 108),Z7196,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3304⟩,⟨⟨Z820,Z5398,Z820,Z820⟩,⟨(R u91 Z1586 91),(R Z6620 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2764,Z7338,Z2764,Z2764⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1124 85),Z5870,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2152 98),Z6987,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2973 121),Z7516,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4935,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6203 u40 40),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,Z7107,Z2382,Z2382⟩,⟨Z3211,Z7732,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z682 14),Z5055,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u85 Z1481 85),Z6452,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u116 Z2578 116),Z7232,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3357⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5443,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1630,Z6884,Z1630,Z1630⟩,⟨Z2808,(R Z7371 u40 40),Z2808,Z2808⟩,Z3666⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4748 u8 8),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1148,(R Z6068 u35 35),Z1148,Z1148⟩,⟨(R u44 Z2224 44),Z7024,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3052,Z7564,Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),Z4955,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1352,(R Z6263 u40 40),Z1352,Z1352⟩,⟨Z2427,(R Z7140 u35 35),Z2427,Z2427⟩,⟨Z3263,(R Z7803 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z735,Z5293,Z735,Z735⟩,⟨(R u14 Z1514 14),(R Z6501 u40 40),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2639,(R Z7263 u35 35),Z2639,Z2639⟩,Z3427⟩,⟨⟨Z933,Z5529,Z933,Z933⟩,⟨Z1654,Z6905,Z1654,Z1654⟩,⟨(R Z2857 u103 103),Z7406,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3764⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4806 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1184,Z6110,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7048,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z3149 121),(R Z7662 u40 40),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4984,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1385 91),(R Z6319 u40 40),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2454 44),Z7171,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3279⟩,⟨⟨Z765,Z5356,Z765,Z765⟩,⟨(R Z1549 u78 78),(R (R Z6570 u35 35) u40 40),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7301,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3512⟩,⟨⟨(R u4 Z1006 4),Z5688,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6930,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2895,Z7441,Z2895,Z2895⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,Z5811,Z1106,Z1106⟩,⟨Z2086,Z6958,Z2086,Z2086⟩,⟨(R u121 Z2941 121),Z7482,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z400 u68 68),(R Z4901 u8 8),(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1239,Z6167,Z1239,Z1239⟩,⟨Z2341,Z7077,Z2341,Z2341⟩,⟨Z3199,(R Z7709 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5030,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1424 91),(R Z6370 u40 40),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),Z7201,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3310⟩,⟨⟨(R Z824 u78 78),Z5402,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u91 Z1596 91),Z6662,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),(R Z7344 u35 35),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4671,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1128 85),Z6032,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 Z2163 98),(R (R Z7001 u35 35) u40 40),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2978 121),(R (R Z7531 u35 35) u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z459,Z4940,Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6226,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2404,Z7113,Z2404,Z2404⟩,⟨Z3234,(R (R Z7774 u35 35) u40 40),Z3234,Z3234⟩⟩,⟨⟨(R u14 Z686 14),Z5228,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u85 Z1493 85),(R Z6464 u40 40),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7237,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3376⟩,⟨⟨Z898,Z5463,Z898,Z898⟩,⟨Z1641,Z6889,Z1641,Z1641⟩,⟨Z2829,(R Z7376 u40 40),Z2829,Z2829⟩,Z3727⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4777 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1157,Z6078,Z1157,Z1157⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7029,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u116 Z3096 116),Z7637,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4963,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,Z6293,Z1357,Z1357⟩,⟨(R Z2433 u103 103),(R Z7146 u40 40),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3267,(R Z7809 u40 40),Z3267,Z3267⟩⟩,⟨⟨Z751,Z5304,Z751,Z751⟩,⟨(R u14 Z1519 14),Z6510,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u116 Z2677 116),(R Z7270 u40 40),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3456⟩,⟨⟨(R u27 Z954 27),Z5591,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1658,Z6911,Z1658,Z1658⟩,⟨Z2863,Z7423,Z2863,Z2863⟩,Z3789⟩⟩,⟨⟨⟨Z334,(R Z4836 u8 8),Z334,Z334⟩,⟨(R u85 Z1189 85),Z6122,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2246 44),Z7053,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3172,Z7673,Z3172,Z3172⟩⟩,⟨⟨Z592,Z4991,Z592,Z592⟩,⟨(R u91 Z1390 91),Z6327,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,Z7176,Z2465,Z2465⟩,Z3283⟩,⟨⟨Z772,Z5364,Z772,Z772⟩,⟨(R u27 Z1554 27),(R Z6590 u35 35),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2706 37),Z7306,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3545⟩,⟨⟨(R u116 Z1030 116),Z5699,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1880 37),Z6935,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2901,(R Z7455 u35 35),Z2901,Z2901⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1072 85),Z5737,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1901 101),Z6943,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2909,(R Z7462 u40 40),Z2909,Z2909⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4855 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1201,(R Z6138 u40 40),Z1201,Z1201⟩,⟨(R u101 Z2304 101),(R Z7060 u40 40),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3180,Z7680,Z3180,Z3180⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4999,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u27 Z1395 27),Z6340,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2476,Z7185,Z2476,Z2476⟩,Z3294⟩,⟨⟨(R u14 Z778 14),Z5372,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u27 Z1565 27),(R Z6605 u40 40),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7314,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3551⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4035 u8 8),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1111,Z5847,Z1111,Z1111⟩,⟨(R u121 Z2106 121),Z6977,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R Z7504 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z405 u68 68),Z4925,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1247,Z6179,Z1247,Z1247⟩,⟨Z2358,(R Z7086 u35 35),Z2358,Z2358⟩,⟨Z3204,Z7721,Z3204,Z3204⟩⟩,⟨⟨(R u14 Z675 14),Z5039,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1429 91),Z6379,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2559,Z7209,Z2559,Z2559⟩,Z3316⟩,⟨⟨Z830,Z5414,Z830,Z830⟩,⟨Z1620,Z6672,Z1620,Z1620⟩,⟨Z2797,Z7351,Z2797,Z2797⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4735 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,Z6044,Z1136,Z1136⟩,⟨Z2207,(R Z7008 u35 35),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7540 u40 40),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z488,Z4946,Z488,Z488⟩,⟨Z1329,Z6240,Z1329,Z1329⟩,⟨Z2412,Z7122,Z2412,Z2412⟩,⟨Z3247,(R Z7786 u35 35),Z3247,Z3247⟩⟩,⟨⟨(R u14 Z691 14),Z5244,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1504,Z6484,Z1504,Z1504⟩,⟨(R Z2616 u52 52),Z7245,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3385⟩,⟨⟨Z909,Z5492,Z909,Z909⟩,⟨Z1647,Z6896,Z1647,Z1647⟩,⟨Z2836,Z7395,Z2836,Z2836⟩,Z3749⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z4787 u8 8),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z1173,Z6092,Z1173,Z1173⟩,⟨(R u44 Z2233 44),Z7037,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3132 121),(R (R Z7652 u35 35) u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4975,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z6302,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,Z7158,Z2439,Z2439⟩,⟨Z3272,(R Z7817 u40 40),Z3272,Z3272⟩⟩,⟨⟨Z757,Z5340,Z757,Z757⟩,⟨Z1531,Z6524,Z1531,Z1531⟩,⟨(R u116 Z2686 116),Z7290,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3473⟩,⟨⟨(R u91 Z980 91),Z5634,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6918,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2888,Z7431,Z2888,Z2888⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1083 85),Z5750,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1974 37),Z6948,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),(R Z7467 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4885 u8 8),Z387,Z387⟩,⟨(R Z1224 u8 8),Z6148,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2313 101),Z7067,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,(R Z7699 u35 35),Z3192,Z3192⟩⟩,⟨⟨(R u14 Z621 14),Z5010,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1399 27),Z6348,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2483 u108 108),Z7191,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3301⟩,⟨⟨Z811,Z5390,Z811,Z811⟩,⟨(R u91 Z1580 91),(R Z6610 u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7334 u35 35),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4301,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z5851,Z1115,Z1115⟩,⟨(R u44 Z2130 44),(R Z6983 u35 35),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2952 57),Z7511,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4932,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1252,(R Z6200 u35 35),Z1252,Z1252⟩,⟨(R (R Z2379 u78 78) u102 102),Z7092,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z3208,Z7726,Z3208,Z3208⟩⟩,⟨⟨(R u14 Z679 14),Z5052,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1470,Z6394,Z1470,Z1470⟩,⟨(R u116 Z2571 116),Z7227,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3351⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5431,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1626,Z6704,Z1626,Z1626⟩,⟨(R Z2804 u102 102),(R Z7365 u35 35),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4745 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z6056,Z1140,Z1140⟩,⟨(R Z2219 u108 108),(R Z7014 u40 40),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7545 u40 40),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z506 u78 78),Z4950,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1345,(R Z6258 u35 35),Z1345,Z1345⟩,⟨Z2420,Z7127,Z2420,Z2420⟩,⟨Z3259,(R Z7794 u35 35),Z3259,Z3259⟩⟩,⟨⟨Z726,Z5261,Z726,Z726⟩,⟨(R u14 Z1510 14),Z6492,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u116 Z2626 116),(R Z7259 u35 35),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3413⟩,⟨⟨Z927,Z5508,Z927,Z927⟩,⟨Z1651,Z6901,Z1651,Z1651⟩,⟨(R Z2853 u103 103),(R Z7402 u35 35),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3756⟩⟩,⟨⟨⟨Z300,(R Z4798 u8 8),Z300,Z300⟩,⟨(R u85 Z1177 85),Z6100,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7044 u35 35),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z3142 121),(R Z7658 u35 35),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u4 Z567 4),Z4979,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u91 Z1382 91),(R Z6316 u35 35),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2447 44),Z7164,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3276⟩,⟨⟨Z761,Z5350,Z761,Z761⟩,⟨Z1541,Z6530,Z1541,Z1541⟩,⟨(R u116 Z2695 116),Z7296,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3493⟩,⟨⟨(R u4 Z995 4),Z5644,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1811,(R Z6924 u40 40),Z1811,Z1811⟩,⟨(R u116 Z2892 116),(R Z7436 u40 40),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5793,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),Z6954,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,⟨(R u121 Z2937 121),Z7478,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z394,(R Z4898 u8 8),Z394,Z394⟩,⟨Z1234,Z6162,Z1234,Z1234⟩,⟨(R u101 Z2322 101),(R Z7073 u35 35),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3196,(R Z7704 u35 35),Z3196,Z3196⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5026,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1421 91),Z6360,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2487 u108 108),Z7197,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3305⟩,⟨⟨Z821,Z5399,Z821,Z821⟩,⟨(R u91 Z1590 91),(R Z6622 u40 40),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),Z7340,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4355,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1125 85),Z5871,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2160 98),Z6989,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2975 121),Z7517,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4936,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6204 u40 40),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2398,(R Z7109 u35 35),Z2398,Z2398⟩,⟨Z3219,(R (R Z7770 u35 35) u40 40),Z3219,Z3219⟩⟩,⟨⟨(R u14 Z683 14),Z5056,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u85 Z1482 85),(R Z6458 u35 35),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7233,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3372⟩,⟨⟨Z883,Z5457,Z883,Z883⟩,⟨Z1631,Z6885,Z1631,Z1631⟩,⟨Z2815,(R Z7372 u40 40),Z2815,Z2815⟩,Z3668⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R Z4749 u8 8),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1154,(R Z6070 u40 40),Z1154,Z1154⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7025,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R Z3074 u52 52),Z7565,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4959,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1354,(R Z6264 u40 40),Z1354,Z1354⟩,⟨(R Z2429 u103 103),(R Z7142 u35 35),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3264,(R Z7805 u40 40),Z3264,Z3264⟩⟩,⟨⟨Z739,Z5296,Z739,Z739⟩,⟨(R u14 Z1516 14),(R Z6502 u40 40),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2646,(R Z7266 u40 40),Z2646,Z2646⟩,Z3441⟩,⟨⟨Z934,Z5569,Z934,Z934⟩,⟨Z1655,Z6906,Z1655,Z1655⟩,⟨(R Z2858 u103 103),Z7408,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3774⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4809 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1186 85),Z6111,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7050,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z3150 121),(R Z7664 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z4985,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨(R u91 Z1387 91),(R Z6320 u40 40),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2459 u40 40),Z7172,(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3280⟩,⟨⟨Z768,Z5360,Z768,Z768⟩,⟨(R Z1550 u78 78),(R (R Z6572 u35 35) u40 40),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7302,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3536⟩,⟨⟨(R Z1011 u52 52),Z5690,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6931,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u116 Z2896 116),Z7442,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z5819,Z1107,Z1107⟩,⟨(R u121 Z2093 121),Z6971,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4902 u8 8),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1241,Z6168,Z1241,Z1241⟩,⟨(R u14 Z2342 14),Z7079,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3200,(R Z7710 u40 40),Z3200,Z3200⟩⟩,⟨⟨(R Z670 u69 69),Z5032,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1425 91),(R Z6371 u40 40),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),Z7203,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3311⟩,⟨⟨(R Z825 u78 78),Z5406,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u91 Z1597 91),Z6664,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),(R Z7345 u40 40),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z4715,Z88,Z88⟩,⟨(R u85 Z1129 85),Z6034,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2166 u108 108),(R Z7003 u35 35),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7533 u35 35),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z465 14),Z4941,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1307,Z6228,Z1307,Z1307⟩,⟨Z2406,Z7115,Z2406,Z2406⟩,⟨Z3239,(R (R Z7775 u35 35) u40 40),Z3239,Z3239⟩⟩,⟨⟨(R u14 Z687 14),Z5232,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1496,Z6470,Z1496,Z1496⟩,⟨(R u98 Z2584 98),(R Z7239 u35 35),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3378⟩,⟨⟨Z904,Z5477,Z904,Z904⟩,⟨Z1642,Z6890,Z1642,Z1642⟩,⟨Z2830,Z7385,Z2830,Z2830⟩,Z3742⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4781 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z6079,Z1158,Z1158⟩,⟨(R u44 Z2229 44),Z7030,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3101 u108 108),Z7638,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4964,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1358,Z6294,Z1358,Z1358⟩,⟨(R Z2434 u103 103),(R Z7147 u40 40),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3268,(R Z7810 u40 40),Z3268,Z3268⟩⟩,⟨⟨Z752,Z5310,Z752,Z752⟩,⟨(R u14 Z1520 14),Z6512,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u116 Z2678 116),(R Z7271 u40 40),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3463⟩,⟨⟨(R u91 Z967 91),Z5595,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6914,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2868,(R Z7425 u35 35),Z2868,Z2868⟩,Z3792⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4838 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1190 85),Z6124,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2276,Z7054,Z2276,Z2276⟩,⟨Z3173,Z7675,Z3173,Z3173⟩⟩,⟨⟨Z603,Z4994,Z603,Z603⟩,⟨(R u91 Z1391 91),Z6328,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2469,Z7177,Z2469,Z2469⟩,Z3284⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨(R u27 Z1558 27),(R Z6592 u35 35),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z7308,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3546⟩,⟨⟨(R u116 Z1033 116),Z5731,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1881 37),(R Z6937 u35 35),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2902 116),(R Z7456 u35 35),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1073 85),Z5747,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6944,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u57 Z2929 57),(R Z7463 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z381,(R Z4856 u8 8),Z381,Z381⟩,⟨Z1202,(R Z6139 u40 40),Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z7062,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7685,Z3181,Z3181⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5000,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1396 27),Z6342,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2477,Z7186,Z2477,Z2477⟩,Z3297⟩,⟨⟨(R Z802 u8 8),Z5382,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),(R Z6606 u40 40),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),Z7317,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4087,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1112,Z5848,Z1112,Z1112⟩,⟨(R u121 Z2109 121),Z6979,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z406,Z4926,Z406,Z406⟩,⟨Z1248,Z6186,Z1248,Z1248⟩,⟨Z2367,(R Z7087 u40 40),Z2367,Z2367⟩,⟨Z3205,Z7722,Z3205,Z3205⟩⟩,⟨⟨(R u14 Z676 14),Z5040,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1430 91),Z6380,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7210,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3317⟩,⟨⟨(R u1 Z833 1),Z5415,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1621,Z6678,Z1621,Z1621⟩,⟨(R Z2800 u102 102),Z7352,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4736 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z6046,Z1137,Z1137⟩,⟨Z2211,(R Z7010 u40 40),Z2211,Z2211⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7541 u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z495,Z4947,Z495,Z495⟩,⟨Z1330,Z6246,Z1330,Z1330⟩,⟨Z2414,Z7123,Z2414,Z2414⟩,⟨Z3251,(R Z7788 u35 35),Z3251,Z3251⟩⟩,⟨⟨(R u14 Z694 14),Z5245,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u14 Z1506 14),Z6486,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2618 u35 35) u52 52),Z7246,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3386⟩,⟨⟨Z921,Z5504,Z921,Z921⟩,⟨Z1648,Z6898,Z1648,Z1648⟩,⟨Z2837,Z7397,Z2837,Z2837⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z4791 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1174 u21 21),Z6094,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z7038,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z3136 121),(R Z7654 u35 35),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4976,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z6303,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2441 44),Z7160,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3273,Z7835,Z3273,Z3273⟩⟩,⟨⟨Z758,Z5341,Z758,Z758⟩,⟨Z1533,Z6526,Z1533,Z1533⟩,⟨(R u116 Z2688 116),Z7292,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3488⟩,⟨⟨Z985,Z5635,Z985,Z985⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6920,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2889,Z7432,Z2889,Z2889⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5751,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2057,(R Z6950 u35 35),Z2057,Z2057⟩,⟨(R u121 Z2933 121),Z7474,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z388,(R Z4886 u8 8),Z388,Z388⟩,⟨(R Z1225 u8 8),Z6151,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2316 101),Z7068,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,(R Z7700 u35 35),Z3193,Z3193⟩⟩,⟨⟨(R u14 Z622 14),Z5021,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u27 Z1400 27),Z6354,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2484 u108 108),(R Z7193 u35 35),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3302⟩,⟨⟨Z812,Z5393,Z812,Z812⟩,⟨(R u91 Z1584 91),(R Z6612 u40 40),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7335 u40 40),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4303,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1122 85),Z5852,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z2148 98),(R Z6984 u40 40),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2953 57),(R Z7513 u35 35),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4933,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6201 u40 40),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2380 u78 78) u102 102),Z7093,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3209,Z7730,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z680 14),Z5053,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u85 Z1475 85),Z6398,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u98 Z2573 98),(R Z7229 u35 35),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z5432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z6706,Z1628,Z1628⟩,⟨(R Z2805 u102 102),(R Z7367 u35 35),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4746 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z6058,Z1141,Z1141⟩,⟨(R Z2220 u108 108),(R Z7015 u40 40),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7554,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z507 u78 78),Z4951,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1347,(R Z6261 u40 40),Z1347,Z1347⟩,⟨Z2421,(R (R Z7137 u35 35) u40 40),Z2421,Z2421⟩,⟨Z3260,(R Z7795 u35 35),Z3260,Z3260⟩⟩,⟨⟨Z728,Z5266,Z728,Z728⟩,⟨(R u14 Z1512 14),(R Z6498 u35 35),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u116 Z2627 116),(R Z7260 u35 35),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3415⟩,⟨⟨Z930,Z5516,Z930,Z930⟩,⟨Z1652,Z6902,Z1652,Z1652⟩,⟨(R Z2855 u103 103),(R Z7403 u40 40),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3757⟩⟩,⟨⟨⟨Z320,(R Z4800 u8 8),Z320,Z320⟩,⟨(R u85 Z1178 85),Z6106,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7045 u40 40),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z3143 121),(R Z7659 u35 35),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z4980,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨(R u91 Z1383 91),(R Z6317 u40 40),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2448 44),Z7166,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3277⟩,⟨⟨Z763,Z5351,Z763,Z763⟩,⟨(R Z1547 u78 78),Z6531,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7298 u35 35),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3495⟩,⟨⟨(R u4 Z1001 4),Z5656,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6926,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2893,Z7438,Z2893,Z2893⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5798,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2061 u102 102) u103 103),Z6956,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨(R u121 Z2939 121),Z7480,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z395,(R Z4899 u8 8),Z395,Z395⟩,⟨Z1235,Z6164,Z1235,Z1235⟩,⟨Z2325,(R Z7074 u40 40),Z2325,Z2325⟩,⟨Z3197,(R Z7706 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5028,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1422 91),(R Z6368 u35 35),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),Z7199,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3307⟩,⟨⟨Z822,Z5400,Z822,Z822⟩,⟨(R u91 Z1591 91),(R Z6624 u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z7341,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4359,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1126 85),Z5872,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z2161 98),Z6990,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2976 121),Z7519,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4937,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6210,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2402,(R Z7110 u40 40),Z2402,Z2402⟩,⟨Z3231,(R (R Z7771 u35 35) u40 40),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z684 14),Z5201,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1483,(R Z6460 u35 35),Z1483,Z1483⟩,⟨(R u116 Z2580 116),Z7235,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3373⟩,⟨⟨Z885,Z5461,Z885,Z885⟩,⟨Z1632,Z6886,Z1632,Z1632⟩,⟨Z2824,(R Z7374 u40 40),Z2824,Z2824⟩,Z3670⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),(R Z4750 u8 8),(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1155,(R Z6072 u40 40),Z1155,Z1155⟩,⟨(R u44 Z2226 44),Z7026,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u116 Z3089 116),(R Z7634 u35 35),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u27 Z531 27),Z4960,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1355,Z6270,Z1355,Z1355⟩,⟨(R Z2430 u103 103),(R Z7143 u35 35),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3265,(R Z7806 u40 40),Z3265,Z3265⟩⟩,⟨⟨Z742,Z5297,Z742,Z742⟩,⟨(R u14 Z1517 14),(R Z6503 u40 40),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u116 Z2674 116),(R Z7267 u40 40),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3443⟩,⟨⟨(R u27 Z941 27),Z5570,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1656,(R Z6908 u35 35),Z1656,Z1656⟩,⟨Z2859,Z7409,Z2859,Z2859⟩,Z3778⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4819 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1187 85),Z6112,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2242 44),Z7051,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3158,(R Z7665 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),Z4986,(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨(R u91 Z1388 91),Z6325,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2463,Z7173,Z2463,Z2463⟩,Z3281⟩,⟨⟨Z770,Z5361,Z770,Z770⟩,⟨(R Z1551 u78 78),(R Z6578 u35 35),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2700,Z7304,Z2700,Z2700⟩,Z3539⟩,⟨⟨(R u116 Z1022 116),Z5691,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6932,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u116 Z2897 116),Z7443,(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5820,Z1108,Z1108⟩,⟨(R u121 Z2096 121),(R Z6973 u35 35),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7487,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z402 u68 68),(R Z4903 u8 8),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1242,Z6170,Z1242,Z1242⟩,⟨(R u14 Z2345 14),Z7080,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3201,(R Z7711 u40 40),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z672 14),Z5033,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1426 91),(R Z6372 u40 40),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z7204,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3312⟩,⟨⟨(R Z826 u78 78),Z5409,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1598 91),Z6666,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2790,Z7347,Z2790,Z2790⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4719,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u85 Z1130 85),Z6038,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2170,(R Z7004 u35 35),Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R Z7534 u35 35),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u14 Z471 14),Z4943,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1321,Z6234,Z1321,Z1321⟩,⟨Z2407,Z7116,Z2407,Z2407⟩,⟨Z3240,(R Z7782 u35 35),Z3240,Z3240⟩⟩,⟨⟨(R u14 Z688 14),Z5235,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1500,Z6474,Z1500,Z1500⟩,⟨(R u98 Z2586 98),(R Z7240 u40 40),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3380⟩,⟨⟨Z905,Z5484,Z905,Z905⟩,⟨Z1643,(R Z6892 u35 35),Z1643,Z1643⟩,⟨Z2831,Z7386,Z2831,Z2831⟩,Z3743⟩⟩,⟨⟨⟨Z247,(R Z4782 u8 8),Z247,Z247⟩,⟨Z1167,Z6080,Z1167,Z1167⟩,⟨(R u44 Z2230 44),Z7034,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),Z7640,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4965,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z6295,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2435,(R Z7149 u40 40),Z2435,Z2435⟩,⟨Z3269,(R Z7811 u40 40),Z3269,Z3269⟩⟩,⟨⟨Z753,Z5323,Z753,Z753⟩,⟨Z1522,Z6514,Z1522,Z1522⟩,⟨(R u116 Z2680 116),Z7280,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3465⟩,⟨⟨(R u91 Z971 91),Z5601,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6915,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2874,(R Z7426 u40 40),Z2874,Z2874⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),(R Z4847 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1193,Z6126,Z1193,Z1193⟩,⟨(R u37 Z2278 37),Z7056,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3174,Z7676,Z3174,Z3174⟩⟩,⟨⟨(R Z612 u68 68),Z4995,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1392 91),Z6329,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2470,(R Z7179 u35 35),Z2470,Z2470⟩,Z3285⟩,⟨⟨Z774,Z5369,Z774,Z774⟩,⟨(R u27 Z1559 27),(R Z6594 u35 35),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),Z7309,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3547⟩,⟨⟨(R Z1036 u68 68),Z5734,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1883 37),(R Z6938 u40 40),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2903 116),(R Z7458 u35 35),(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29619 ok29619)
