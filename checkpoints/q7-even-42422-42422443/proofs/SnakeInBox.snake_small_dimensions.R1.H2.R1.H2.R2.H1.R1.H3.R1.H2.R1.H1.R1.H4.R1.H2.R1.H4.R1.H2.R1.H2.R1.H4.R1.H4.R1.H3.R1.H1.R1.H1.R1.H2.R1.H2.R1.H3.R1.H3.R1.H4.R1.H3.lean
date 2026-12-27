import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s37135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8191201135623248773156) (lf 57349)) (node (lf 3959808045) (lf 1135014320561684532) (lf 3959808045) (lf 3959808045)) (node (lf 745539) (lf 16576004104) (lf 745539) (lf 745539)) (node (lf 139104127393965) (lf 81365202747400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147337511141389) (lf 3457393) (lf 108860241739846) (lf 147337511141389)) (node (lf 1532083) (lf 1026937272601968724) (lf 1532083) (lf 1532083)) (node (lf 117112149942421) (lf 129749620252684) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 129750962896904) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 900827138327379996) (lf 10268893333) (lf 10268893333)) (node (lf 8254873627) (lf 1144052853146370172) (lf 8254873627) (lf 8254873627)) (node (lf 8389402653) (lf 84667764465690) (lf 8389402653) (lf 8389402653)) (node (lf 115457138711701987074490430) (lf 122054381387788) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15101075615) (lf 783720902490964012) (lf 15101075615) (lf 15101075615)) (node (lf 12819325087) (lf 8265042159511796252716) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1112518863486812228) (lf 1892455) (lf 1892455)) (node (lf 3424531) (lf 8781343814799604269076) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1138823) (lf 3211601) (lf 1062939679261327396) (lf 1138823)) (node (lf 7315234853) (lf 1135014320964337722) (lf 7315234853) (lf 7315234853)) (node (lf 1794187) (lf 108856349188104) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 81369229328392) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 1080981567642140758) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038151) (lf 98416625664014) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 882786895388639244) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501156891) (lf 774706006654812190) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 8855211860285916020764) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1112496871106445348) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023743041) (lf 882790193923571726) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15235063971) (lf 1026915282369413164) (lf 15235063971) (lf 15235063971)) (node (lf 1581241) (lf 8265006135112823734324) (lf 1581241) (lf 1581241)) (node (lf 16175128777) (lf 1062958375723958342) (lf 16175128777) (lf 16175128777)) (node (lf 3326235) (lf 8781532965983954173972) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 8191246184813662093372) (lf 1409392645)) (node (lf 4228243471) (lf 1035935129564659776) (lf 4228243471) (lf 4228243471)) (node (lf 14966972615) (lf 8590909448) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186193) (lf 891802890870751240) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 83418980840616371656237074) (lf 864774700667502616) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123072213014) (lf 1117015865977405536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 129754385448974) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 846766893925957644) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 1116999920575774750) (lf 1946329101) (lf 1946329101)) (node (lf 95509714830349899516968988) (lf 8855446047466539712540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 90168544387108) (lf 6913040483) (lf 6913040483)) (node (lf 3195139) (lf 891816085010481166) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 954870335063883822) (lf 125906229469349) (lf 125906229469349)) (node (lf 7822338331541218279556) (lf 9298167925027583557696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117019166727536808) (lf 135805524607056) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3326251) (lf 738675006653104154) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3424615) (lf 8707755023276515573828) (lf 4764852231)) (node (lf 12953428137) (lf 1008916280780783688) (lf 12953428137) (lf 12953428137)) (node (lf 5839151123) (lf 135802302988300) (lf 5839151123) (lf 5839151123)) (node (lf 2007267) (lf 1062957271447273480) (lf 2007267) (lf 2007267))) (node (node (lf 2080563219) (lf 1134990678310223896) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 1080990367493259366) (lf 4362543129) (lf 4362543129)) (node (lf 745499) (lf 81369229582356) (lf 745499) (lf 745499)) (node (lf 70926889492541) (lf 107757508788236) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579287) (lf 954870334661230632) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 8855446054063609479208) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789637) (lf 1062952874139287612) (lf 15369789637) (lf 15369789637)) (node (lf 3227913) (lf 129749620490254) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 837768496066019380) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 9372026976508780085344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 129750962987116) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 891797393983979546) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 7305793448880598712356) (lf 155655)) (node (lf 7181131821) (lf 878307492936286266) (lf 7181131821) (lf 7181131821)) (node (lf 1695949) (lf 84665818103816) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 107756703039496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997190170861574) (lf 3391859) (lf 1062958372301406278) (lf 1215997190170861574)) (node (lf 33538930286629) (lf 1080980468130512980) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 130849266098188) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 90162369511436) (lf 7852433461) (lf 7852433461))) (node (node (lf 1515673) (lf 1026906486276390940) (lf 1515673) (lf 1515673)) (node (lf 138001528610971) (lf 9297861658262689251352) (lf 138001528610971) (lf 138001528610971)) (node (lf 1567320846489042972) (lf 999897533902471194) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1148555360443678942) (lf 693635708220506126) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1843357) (lf 837764098019508268) (lf 1843357) (lf 1843357)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 1112519962998456388) (lf 16040911075) (lf 16040911075)) (node (lf 3277077) (lf 738671708118220820) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342673) (lf 8781650068370359042084) (lf 1204363)) (node (lf 33538124849165) (lf 900825483422752832) (lf 33538124849165) (lf 33538124849165)) (node (lf 15839371460) (lf 7986610184) (lf 15839371460) (lf 15839371460)) (node (lf 140203773485287) (lf 81372450553864) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1135024763170685014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 103366105989134) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 1062930883167813644) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 864777999202385950) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 7084360458003596869660) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265145767599913156766) (lf 98417297195044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590849) (lf 1062934181702746126) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894275619) (lf 1116987274916986924) (lf 55528894275619) (lf 55528894275619)) (node (lf 680003) (lf 9298167918430513791028) (lf 680003) (lf 680003)) (node (lf 16712081637) (lf 1071965570952183878) (lf 16712081637) (lf 16712081637)) (node (lf 3309861) (lf 8781541973183208931348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 999902477678149692) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1116998270033264704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 7986069516) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194349) (lf 1071946878649925640) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 1144037463741677664) (lf 1564851) (lf 1564851)) (node (lf 15101141145) (lf 12013535246) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 999889283538255884) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861595) (lf 1144021518340046878) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 9150666010240467468316) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 1112496872717058108) (lf 15504007331) (lf 15504007331)) (node (lf 3293443) (lf 103362683437070) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 1026916381881040942) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 135805658841168) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 7231970438291049119770) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 1062957271447371844) (lf 13356032135)) (node (lf 16174817453) (lf 1080973871060746312) (lf 16174817453) (lf 16174817453)) (node (lf 14698586323) (lf 135802839924748) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 999907975236206600) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 878288799225069596) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 1144040758518464614) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 1062930883168067604) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 107760730013708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14966841503) (lf 1026913083346157608) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 6862999537914772619308) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 103362683437107) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244301) (lf 1071978764487606286) (lf 3244301) (lf 3244301))) (node (node (lf 1333096278779019300) (lf 900818890849321012) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 44535120453641) (lf 16576307208) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930661) (lf 939622408) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 891797397205205018) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548883) (lf 3539273) (lf 8781532974780047196196) (lf 548883)) (node (lf 1342104577880981538) (lf 1008913531397734458) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679499) (lf 98417296834568) (lf 1679499) (lf 1679499)) (node (lf 62129856929895) (lf 129749619949576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9961593105864873598982) (lf 3539315) (lf 122054381387856) (lf 9961593105864873598982)) (node (lf 64324987297813) (lf 1135023663659057236) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641372183) (lf 8590352396) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 5368823820) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859676187) (lf 1116978478823964700) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126003273486450842) (lf 8264979098121896673304) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034775) (lf 1112519960179884058) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023841401) (lf 891794094777597966) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1843393) (lf 878307491996762156) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 9150593961442522431532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 135802840416324) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 7231970434992514236436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1071946879858491428) (lf 1597587)) (node (lf 12684992677) (lf 963875882702389312) (lf 12684992677) (lf 12684992677)) (node (lf 7449747535) (lf 129754385448968) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 891797393312530440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190509587) (lf 125353654517827) (lf 46731190509587) (lf 46731190509587)) (node (lf 466967) (lf 1026943869671735392) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 108859637678094) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515448) (lf 846761396367736844) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 963857191004717086) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 8265006121918684200988) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371950412022486253726) (lf 1112511164757819428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926621089889) (lf 882795691481792526) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 55528894341157) (lf 1144008872681259052) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 108860242059334) (lf 16711983273) (lf 16711983273)) (node (lf 3457321) (lf 1071938082557263892) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8707863105269526151228) (lf 13221798021)) (node (lf 11745468585) (lf 1135014321366990912) (lf 11745468585) (lf 11745468585)) (node (lf 1513271052884099144) (lf 135800021008396) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 958547) (lf 103359462211592) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309074) (lf 1008913529116033048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023615) (lf 1080989267981631588) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227672) (lf 1112479277846396948) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816731) (lf 882808885621522444) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302559) (lf 810740301231980584) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 9372062967922403770396) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 103362079621180) (lf 59930162520101) (lf 59930162520101)) (node (lf 3449251) (lf 1071964470836232206) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855876) (lf 1080959575597277230) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 9298167929425630068808) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 909419) (lf 16576938064) (lf 909419) (lf 909419)) (node (lf 3506485) (lf 8781496940485470027802) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 8781650085962545086532) (lf 9740061028098481635332)) (node (lf 1974465) (lf 1135017066589290568) (lf 1974465) (lf 1974465)) (node (lf 5704933445) (lf 135802974158860) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 122052099571720) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 783712106397941788) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 1135039056821846128) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 1071938082557026324) (lf 16846119067) (lf 16846119067)) (node (lf 139105000128700) (lf 1071965570347876364) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10671595673) (lf 1080956277062393896) (lf 10671595673) (lf 10671595673)) (node (lf 4228341807) (lf 7084387488397454164012) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 891820490371940420) (lf 16443547845) (lf 16443547845)) (node (lf 3162383) (lf 130850474541070) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 1008913530995081268) (lf 11342766245) (lf 11342766245)) (node (lf 1477224663142137864) (lf 98417297514532) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429788193594314408036) (lf 103358119641096) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 84670985928730) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 8707755005684329529380) (lf 1138821)) (node (lf 1342130966965370914) (lf 1080971125435793466) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695883) (lf 103362079457288) (lf 1695883) (lf 1695883)) (node (lf 61030076833839) (lf 738671705165299720) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570207763) (lf 3424633) (lf 8781713150650979549278) (lf 5570207763)) (node (lf 103916265447589) (lf 1008923973604081750) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 81367283171342) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547861) (lf 8590049292) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 1144000076588236828) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026797) (lf 6862963500321660567580) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938719) (lf 846766897885577252) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023808625) (lf 1071938082556772366) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 303139) (lf 954870334929666092) (lf 303139) (lf 303139)) (node (lf 12953575613) (lf 9372026947921477763116) (lf 12953575613) (lf 12953575613)) (node (lf 16175128805) (lf 135802974240838) (lf 16175128805) (lf 16175128805)) (node (lf 3195163) (lf 846758102396534804) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8707746011679214305340) (lf 872488965)) (node (lf 129754989961380) (lf 1008913531800387648) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 130853897093128) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 1071941381091704840) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 774702708119928856) (lf 46732801155093) (lf 46732801155093)) (node (lf 417815) (lf 1080987065200279648) (lf 417815) (lf 417815)) (node (lf 16711868569) (lf 16576544782) (lf 16711868569) (lf 16711868569)) (node (lf 2039993) (lf 999883785980035084) (lf 2039993) (lf 2039993))) (node (node (lf 33537051025421) (lf 1026907585788018718) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 9298059818845317169180) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329681) (lf 1071946878650048548) (lf 70925010329681) (lf 70925010329681)) (node (lf 116061638510497148659695712) (lf 1062939679260966926) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 88255274414894044026257412) (lf 864786795295408174) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868501719538221060) (lf 8265042170506912530496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711753897) (lf 122053777408080) (lf 16711753897) (lf 16711753897)) (node (lf 3195179) (lf 1071938083765469204) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3506533) (lf 1062952874743267388) (lf 2617319431)) (node (lf 16174669993) (lf 954873085252239432) (lf 16174669993) (lf 16174669993)) (node (lf 5839167571) (lf 135800692178956) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 103362683437064) (lf 811059) (lf 811059))) (node (node (lf 1677910035) (lf 1080947482781679640) (lf 1677910035) (lf 1677910035)) (node (lf 3825639465) (lf 1135032463510175844) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 882803943187972116) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062952873400696844) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 878307491728326696) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 9371720695450234617886) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 999902479355985980) (lf 59930162274341) (lf 59930162274341)) (node (lf 3383707) (lf 1062958370958917646) (lf 3383707) (lf 3383707))) (node (node (lf 6912598055) (lf 1135002772938129454) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 9372026969911710318676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726115) (lf 1071986465699643500) (lf 15906726115) (lf 15906726115)) (node (lf 3473719) (lf 8191237158922709663770) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205152083657170948) (lf 3260783) (lf 1071964472044535876) (lf 9740205152083657170948)) (node (lf 483379) (lf 963886877818667092) (lf 483379) (lf 483379)) (node (lf 7852433429) (lf 16576544780) (lf 7852433429) (lf 7852433429)) (node (lf 8121131109) (lf 1062971565098647560) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261038683667218452) (lf 878304192388087836) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228358203) (lf 1135043454868357240) (lf 4228358203) (lf 4228358203)) (node (lf 8389353557) (lf 806234503587856410) (lf 8389353557) (lf 8389353557)) (node (lf 2089087) (lf 130849266335756) (lf 2089087) (lf 2089087))) (node (node (lf 12953313433) (lf 1134999474403246120) (lf 12953313433) (lf 12953313433)) (node (lf 12953575611) (lf 9297996777246626889772) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 135802840023108) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455))) (node (node (lf 1384613) (lf 1080971125033140276) (lf 1384613) (lf 1384613)) (node (lf 1646789) (lf 12012584968) (lf 1646789) (lf 1646789)) (node (lf 13429788193594314358828) (lf 122052099014664) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3547567) (lf 1071941382300352538) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 8707709969688055742500) (lf 155653)) (node (lf 7181033517) (lf 1144013269854871604) (lf 7181033517) (lf 7181033517)) (node (lf 876611) (lf 81367283171336) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 84664140283912) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1206988891270258692) (lf 3482023) (lf 8707863110767084290118) (lf 1206988891270258692)) (node (lf 1466531) (lf 1026937276360065108) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 129754385448972) (lf 16443416773) (lf 16443416773)) (node (lf 8389566517) (lf 130850474541064) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253527) (lf 954870333855924252) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550665754) (lf 1144052856904466556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304349) (lf 98416626106394) (lf 8389304349) (lf 8389304349)) (node (lf 140204578824415) (lf 1071986461069115404) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1286297) (lf 878297596391964716) (lf 1286297) (lf 1286297)) (node (lf 17114325179) (lf 8855337969871575646252) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 1071964470836232243) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490067) (lf 693635715065659412) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1204359) (lf 3244369) (lf 1071946878650286116) (lf 1204359)) (node (lf 4094009357) (lf 1144016569262653498) (lf 4094009357) (lf 4094009357)) (node (lf 1925259) (lf 108863664209928) (lf 1925259) (lf 1925259)) (node (lf 140203907735783) (lf 999880487445102600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 1080981571400237142) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 90163376324622) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 891794094777597964) (lf 974951) (lf 974951))) (node (node (lf 10404369013426366930962) (lf 878296495940796446) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 9297933718055750565916) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 891811143516471332) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 891797393312530446) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1351717) (lf 1026927928967725100) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8265042163909842763828) (lf 1597507) (lf 1597507)) (node (lf 16711999689) (lf 1062958371697426502) (lf 16711999689) (lf 16711999689)) (node (lf 3440927) (lf 882786899415564308) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3277149) (lf 8707755018878469062716) (lf 2483134469)) (node (lf 7449468943) (lf 1080969473014235200) (lf 7449468943) (lf 7449468943)) (node (lf 16040714439) (lf 16576937992) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723052) (lf 90165322481672) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371454885892) (lf 864774695835664408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 1135030260728823904) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 130849266098190) (lf 14295834777) (lf 14295834777)) (node (lf 8255266875) (lf 882795691481792524) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878293) (lf 1134993976845107230) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187765) (lf 9150593952646429409308) (lf 106115557187765) (lf 106115557187765)) (node (lf 7181475939) (lf 882808885621522483) (lf 7181475939) (lf 7181475939)) (node (lf 3219847) (lf 103359462211598) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 963865987097739310) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 9371954901322555981888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664419893416) (lf 130849266335795) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3440943) (lf 8707601877799440515098) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3457383) (lf 8781541999571487998020) (lf 4765048839)) (node (lf 1417385) (lf 1026930675532202056) (lf 1417385) (lf 1417385)) (node (lf 6107586579) (lf 107756703342604) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 1071964470836232200) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 1135014318682636312) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 1117019164512288870) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 98416223453204) (lf 8255168603) (lf 8255168603)) (node (lf 8658067517) (lf 999906875724562444) (lf 8658067517) (lf 8658067517))) (node (node (lf 12819095707) (lf 963877533915988008) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808194401632412) (lf 9371954888128416448552) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15369789605) (lf 1112518862949941308) (lf 15369789605) (lf 15369789605)) (node (lf 3326217) (lf 130849266335758) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 878304193998700596) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9298276029010826690656) (lf 1646665) (lf 1646665)) (node (lf 62129722712165) (lf 130850474541107) (lf 62129722712165) (lf 62129722712165)) (node (lf 3506491) (lf 8191246166121964421146) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 882795692287361060) (lf 286727)) (node (lf 3959808035) (lf 900827140340645946) (lf 3959808035) (lf 3959808035)) (node (lf 1679555) (lf 98416625664008) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 108856348885000) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1216014782356905990) (lf 3424627) (lf 1071965571556163654) (lf 1216014782356905990)) (node (lf 33538930286613) (lf 1080980471888609364) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 130853897093132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980582645) (lf 103358119657484) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 7379472332187444281368) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846086340636) (lf 1062947928685772826) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1148555360443678910) (lf 738671705165299726) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15101075613) (lf 878304193461829676) (lf 15101075613) (lf 15101075613)) (node (lf 9371810785588751483038) (lf 8855401020266358947884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007367) (lf 107760730013747) (lf 15504007367) (lf 15504007367)) (node (lf 3375385) (lf 8191093040436098662420) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3342675) (lf 999889285820432420) (lf 1335435)) (node (lf 59927477723173) (lf 900827140743299136) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 16576544776) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 738675003700232200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002839869819446395028) (lf 1135024766928781398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150857) (lf 103362079457294) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 1071938082556772364) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 878307491057238046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 9297969746852769595420) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194654) (lf 90167940087844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889525345) (lf 1071941381091704846) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 29140078370853) (lf 1116999921515298860) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 9371954894725486215220) (lf 811075) (lf 811075)) (node (lf 16175112393) (lf 1112519963132674118) (lf 16175112393) (lf 16175112393)) (node (lf 3375401) (lf 891794098670321684) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 1062952873400860732) (lf 4630814725)) (node (lf 16040452263) (lf 1116999922857476160) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 16576004108) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974511) (lf 90168543707144) (lf 1974511) (lf 1974511))) (node (node (lf 117110136348821) (lf 954846693215076376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466535) (lf 1035953267949748324) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 8590909454) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 1062939679260966924) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 774711504212951080) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 9298239962830412316700) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 891816092325429308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 891820483057057806) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1026927929101942830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 9372062987713613070400) (lf 47834058006599) (lf 47834058006599)) (node (lf 893035) (lf 8590590003) (lf 893035) (lf 893035)) (node (lf 3391797) (lf 7305757414586021543962) (lf 3391797) (lf 3391797)))) (node (node (node (lf 108862792450183) (lf 3195245) (lf 1071964470836330564) (lf 108862792450183)) (node (lf 1974445) (lf 1080973874818842696) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 108856349188108) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 1062958370958917640) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 1144040762276560998) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 1062947928283119636) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 108857020432396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076311) (lf 1026927928699289640) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 103366106546236) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 122054381387790) (lf 3260685) (lf 3260685))) (node (node (lf 10920724715757726105608) (lf 900827139937992756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 12013461512) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722662957) (lf 81365202731016) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309885) (lf 999883785980477466) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 882795695508586532) (lf 548899)) (node (lf 1342130966160048162) (lf 1026922978950807610) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695939) (lf 135800692178952) (lf 1695939) (lf 1695939)) (node (lf 62129856929839) (lf 130849265795080) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 3252619) (lf 1071986461069115472) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1135023667417153620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 12013535244) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980549861) (lf 122052099031052) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 1116999920441557020) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 9372026936926361485336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 98416626499610) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841393) (lf 81369229328398) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880251736216) (lf 900814492802809900) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 11806492703664705601592) (lf 9298167914032467279916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 108857020432435) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490073) (lf 7305757411287486660628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3408215) (lf 7305793462074738245692) (lf 1597603)) (node (lf 15906218149) (lf 963877535526600768) (lf 15906218149) (lf 15906218149)) (node (lf 5436465167) (lf 129750358917128) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762365821102) (lf 84667764260872) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122323) (lf 131950724382787) (lf 46732801122323) (lf 46732801122323)) (node (lf 974905) (lf 1026943873429831776) (lf 974905) (lf 974905)) (node (lf 16711950551) (lf 5369126926) (lf 16711950551) (lf 16711950551)) (node (lf 1693419988264583224) (lf 882790193923571724) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944730714125) (lf 963877533244899358) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 8855301932278463594524) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 1062939679261089828) (lf 1843297) (lf 1843297)) (node (lf 70926621089857) (lf 891802890870751246) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88253503491431971867082756) (lf 1144008871808360492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1859779) (lf 9298167921729048674362) (lf 1859779) (lf 1859779)) (node (lf 16712081609) (lf 135802974634054) (lf 16712081609) (lf 16712081609)) (node (lf 3506473) (lf 81372451045396) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1105927) (lf 3375461) (lf 8781650081564498575420) (lf 1105927)) (node (lf 12953444525) (lf 1144019867797536832) (lf 12953444525) (lf 12953444525)) (node (lf 1513271053890756686) (lf 90163376324620) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958515) (lf 999902477677985800) (lf 958515) (lf 958515))) (node (node (lf 7822230218758660702340) (lf 1026904287253135384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 1117018061242564708) (lf 1368215) (lf 1368215)) (node (lf 1117010369560772760) (lf 846758097833058324) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816699) (lf 891816085010481164) (lf 17114816699) (lf 17114816699))) (node (node (lf 17044242358287) (lf 878300894658461736) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 9372080982320913285148) (lf 139101174472861) (lf 139101174472861)) (node (lf 55531981545509) (lf 135802303152188) (lf 55531981545509) (lf 55531981545509)) (node (lf 3482023) (lf 107760730013710) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9371954905720602493000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876643) (lf 1062971569863491678) (lf 876643) (lf 876643)) (node (lf 3359031) (lf 846761400931418138) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143286557491204) (lf 3342701) (lf 999906878006476868) (lf 9740205143286557491204)) (node (lf 1080969475363537064) (lf 1135017070347386952) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 5704933397) (lf 5369126924) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056518695862450) (lf 129749620490248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31337759285257) (lf 810733699330375708) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711688377) (lf 1135039060579942512) (lf 16711688377) (lf 16711688377)) (node (lf 6510305365) (lf 1071955127537877012) (lf 6510305365) (lf 6510305365)) (node (lf 139105000063164) (lf 108860241657868) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1302685) (lf 1080971124227833896) (lf 1302685) (lf 1302685)) (node (lf 4228341791) (lf 7379535393577343860780) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 891820486345408580) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 6051225691885624573972) (lf 3211535) (lf 3211535))) (node (node (lf 11342766245) (lf 1026919680415924276) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 12013461584) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144620) (lf 107756703023112) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 8781650062872800903194) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8781541981979301953572) (lf 1204357)) (node (lf 1417261) (lf 1116994971498381370) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 107764152565768) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 846758097832804360) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 3449251) (lf 1062971566440939614) (lf 1812127763)) (node (lf 103916265447573) (lf 1008923977362178134) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 98416222961678) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 693635708220506124) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707987) (lf 1144021518205829148) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026781) (lf 7084324429206577840156) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 882795691481915428) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 81372450553870) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 319523) (lf 1008900883859898412) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 9372062976718496792620) (lf 1581247) (lf 1581247)) (node (lf 16711999717) (lf 999907976914124870) (lf 16711999717) (lf 16711999717)) (node (lf 3244315) (lf 7305793440084505690132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 8781532987974186729532) (lf 1409359877)) (node (lf 1433647) (lf 1026926277485690944) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 135805658841096) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 84670985486344) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 46732801187861) (lf 46732801187861)) (node (lf 319511) (lf 1080987063388209219) (lf 319511) (lf 319511)) (node (lf 15101239497) (lf 122052099334158) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 1062934181702746124) (lf 2056315) (lf 2056315))) (node (node (lf 1946378253) (lf 1026927928028200990) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899919687724) (lf 9371846795140289593372) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8657838161) (lf 1071955128611618852) (lf 8657838161) (lf 8657838161)) (node (lf 116061638510497148122693696) (lf 1071946878649925646) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 88255274414894044227608580) (lf 878307492130979886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 8855337980866691924032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664420122824) (lf 129749620490291) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3244331) (lf 6936714446720102334490) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3539301) (lf 1071960073998024764) (lf 4764803079)) (node (lf 1581231) (lf 963880280748900424) (lf 1581231) (lf 1581231)) (node (lf 6107603027) (lf 103358119960588) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 891820483057057800) (lf 679987) (lf 679987))) (node (node (lf 2080579607) (lf 1080971123154092056) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 1144039659006836836) (lf 3825639449) (lf 3825639449)) (node (lf 778331) (lf 882786898811584532) (lf 778331) (lf 778331)) (node (lf 8389615725) (lf 1071960072789655564) (lf 8389615725) (lf 8389615725))) (node (node (lf 52231030431759) (lf 900812293779554344) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905906333) (lf 9372026940224896368670) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604257418382426180) (lf 1112511166368432188) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490055) (lf 1071965570347876366) (lf 3490055) (lf 3490055))) (node (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 9150621006130030886998) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1071986461673111660) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 8707745992987516633114) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1269899) (lf 3285391) (lf 999907975236288582) (lf 1269899)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 12544308434414017740820) (lf 122052099334156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 1071978764487606280) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428896601853558792) (lf 864776899690758172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094124059) (lf 1135043458626453624) (lf 4094124059) (lf 4094124059)) (node (lf 6107602973) (lf 846775146571595802) (lf 6107602973) (lf 6107602973)) (node (lf 70927023726687) (lf 8590589964) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15100797081) (lf 1135014319756378152) (lf 15100797081) (lf 15100797081)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 999906881429028932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326223) (lf 693635711844433940) (lf 3326223) (lf 3326223))) (node (node (lf 12416524453) (lf 1116991672963498036) (lf 12416524453) (lf 12416524453)) (node (lf 647235) (lf 16575987720) (lf 647235) (lf 647235)) (node (lf 139104396091621) (lf 129749619933192) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178821) (lf 7231970443788607258660) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 8781496945983028166692) (lf 286725)) (node (lf 3959791651) (lf 1144021519816441908) (lf 3959791651) (lf 3959791651)) (node (lf 876635) (lf 98416222961672) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 90162369511432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603750407) (lf 3539313) (lf 999907977518104646) (lf 25840603750407)) (node (lf 1466515) (lf 1035944471856726100) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 129750358917132) (lf 14295802005) (lf 14295802005)) (node (lf 7852564565) (lf 81365202747404) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 1008892087766876188) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 6346382606463792283672) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043028) (lf 84670381948954) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 140204578824383) (lf 129750962896908) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15100780697) (lf 810742500255236140) (lf 15100780697) (lf 15100780697)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 1071964475467087940) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178773) (lf 6936714443421567451156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3260753) (lf 90168544067620) (lf 1335431)) (node (lf 7315365933) (lf 1144021520219095098) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 5369126920) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507192058031) (lf 1062930883167813640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 1117010364661170262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 98417296834574) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 81369229328396) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 810734803673841694) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064438813) (lf 9371720694350722990108) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 1112497970618089508) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590897) (lf 84667764260878) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 29139809902627) (lf 1080958477897957420) (lf 29139809902627) (lf 29139809902627)) (node (lf 565315) (lf 8855337974269622157364) (lf 565315) (lf 565315)) (node (lf 16711999657) (lf 1112518863621029958) (lf 16711999657) (lf 16711999657)) (node (lf 3490079) (lf 891794095449096212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 8781541995173441486908) (lf 4630618117)) (node (lf 61026049777679) (lf 1080969471201927232) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 3422666764) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171728) (lf 999889283538255880) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 83418980840616371656237060) (lf 878307490654584856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 1135030264486920288) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 130853897093134) (lf 16711852185) (lf 16711852185)) (node (lf 8255135803) (lf 891802890870751244) (lf 8255135803) (lf 8255135803))) (node (node (lf 4093878285) (lf 1135014319085289502) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 9298167905236374257692) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 882808893070671932) (lf 7181492323) (lf 7181492323)) (node (lf 3227907) (lf 999902477677985806) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436549) (lf 1008901983371526190) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 9150666030031676768320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664285675688) (lf 130853897093200) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3457327) (lf 8781388854094412939290) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79187223900077411688054791) (lf 3506535) (lf 891820486949388356) (lf 79187223900077411688054791)) (node (lf 16174653609) (lf 1026930679290298440) (lf 16174653609) (lf 16174653609)) (node (lf 102157552558725185994768402) (lf 107764152565772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 107760730013704) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 1143997877564981272) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 1135033559263707238) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 81371847065620) (lf 6376087579) (lf 6376087579)) (node (lf 8389566573) (lf 1062957271447273484) (lf 8389566573) (lf 8389566573))) (node (node (lf 14966579355) (lf 1008898684836642856) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808193998979228) (lf 9150666016837537234984) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681093) (lf 1071960072789655603) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178765) (lf 8590589966) (lf 3178765) (lf 3178765))) (node (node (lf 31338833158153) (lf 864790093830291508) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 9372063005305799114848) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 130853897240686) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522875) (lf 8707755000186771390490) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 8191237164420267802660) (lf 548871)) (node (lf 7181033507) (lf 954870335869190202) (lf 7181033507) (lf 7181033507)) (node (lf 1794253) (lf 135800021008392) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 5368823816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1216014783430647814) (lf 3473779) (lf 1062971565098647632) (lf 1216014783430647814)) (node (lf 31339638464533) (lf 1117009265149542484) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 130849870561292) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 107756703039500) (lf 16712114405) (lf 16712114405))) (node (node (lf 17044376608787) (lf 1080949681804935196) (lf 17044376608787) (lf 17044376608787)) (node (lf 1126004373065261234) (lf 9371720692151699734552) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1567320846488993820) (lf 1071941381091909658) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1148555360443547838) (lf 846758097832804366) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1581209) (lf 864785695783780396) (lf 1581209) (lf 1581209)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 107764153057348) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 8707601874500905631764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597579) (lf 3391829) (lf 8781713118765142343716) (lf 1597579)) (node (lf 59926403915789) (lf 954868683447631936) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 122052099334152) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017742) (lf 846761396367736840) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857884217955877012) (lf 1144031962425442390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868629) (lf 107764152565774) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 81372450553868) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 954849991749959710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 135800692539428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889525313) (lf 84670985486350) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 55528357437477) (lf 1135001673426501676) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 9298239976024551850036) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 108860241657907) (lf 16175112361) (lf 16175112361)) (node (lf 3408169) (lf 999880487445594132) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 1071960072789819452) (lf 11074183301)) (node (lf 16040583343) (lf 1135012668542779456) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771784) (lf 98416222961676) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974509) (lf 882808885621522440) (lf 1974509) (lf 1974509))) (node (node (lf 6641530511650192507012) (lf 954870333587488792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466519) (lf 1035953271707844708) (lf 1466519) (lf 1466519)) (node (lf 16711753881) (lf 806229005626982420) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 1071946878649925644) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 878296496611885096) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 9372026939125384740892) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 103359462211635) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 107757508788238) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 1035923581135798318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9372081002112122585152) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960547) (lf 12013535312) (lf 7449960547) (lf 7449960547)) (node (lf 3424565) (lf 846761397710192666) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852209157) (lf 3244397) (lf 107760730112068) (lf 40133852209157)) (node (lf 1581225) (lf 1117002668079775816) (lf 1581225) (lf 1581225)) (node (lf 8043744303020015894674) (lf 108863664209932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 1071965570347876360) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 774704907143184412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1117024658312331376) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1062930883906732052) (lf 14967070875) (lf 14967070875)) (node (lf 139105000128748) (lf 999907975236206604) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 122608365592731) (lf 1035920282600914984) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 103362683920444) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 1071986461069115406) (lf 3293453) (lf 3293453))) (node (node (lf 1333096278779019272) (lf 954870335466537012) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1477224663142154308) (lf 12013461516) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68727060930605) (lf 84664140267528) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 1062934181703188506) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 891802891542118436) (lf 9518817198302440767492)) (node (lf 1342130966965370924) (lf 1026927929907249210) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794255) (lf 103358119960584) (lf 1794255) (lf 1794255)) (node (lf 69826572574823) (lf 8590049288) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 3375481) (lf 129750962896976) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1144030862913814612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 8590909452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 129749619949580) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673615379) (lf 1134992877333479452) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548349) (lf 9297915703657241051164) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 84670986248218) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841377) (lf 999880487445102606) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1335331) (lf 900827139401121836) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601592) (lf 9371954890327439704108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143297191) (lf 108863664291910) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522841) (lf 846758099175309332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 882808886426894396) (lf 7158066364012550996100)) (node (lf 15906349229) (lf 1008911878976176192) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 135805524606984) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 999883785980035080) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29139004497941) (lf 878287699444989976) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 1035951068926492768) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 12013142030) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623416) (lf 891797393312530444) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 33537051025429) (lf 1008893187278503966) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 9150449837458353291292) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338129) (lf 1062947929356861476) (lf 6510338129) (lf 6510338129)) (node (lf 70926620958785) (lf 90165322481678) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044227608610) (lf 1144021519279570988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 122052099571763) (lf 16712081577) (lf 16712081577)) (node (lf 3522857) (lf 8781713109969049321492) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1006706695) (lf 3391845) (lf 999902479959965756) (lf 1006706695)) (node (lf 1433773) (lf 1144019866924638272) (lf 1433773) (lf 1433773)) (node (lf 1513271053890756680) (lf 98417296834572) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974947) (lf 1062952873400696840) (lf 974947) (lf 974947))) (node (node (lf 7822230220957683957892) (lf 1026927927625547800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 1117018065000661092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 846758101792555028) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846119099) (lf 103359462211596) (lf 16846119099) (lf 16846119099))) (node (node (lf 34636696870927) (lf 837761898996252712) (lf 34636696870927) (lf 34636696870927)) (node (lf 103915996946589) (lf 7895981169550786134046) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 999902477677985843) (lf 64328745918533) (lf 64328745918533)) (node (lf 3514795) (lf 108857020432398) (lf 3514795) (lf 3514795))) (node (node (lf 3154452519) (lf 1116988374428614702) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007723) (lf 1071978769118249054) (lf 1007723) (lf 1007723)) (node (lf 3408183) (lf 7305793443383040573466) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205152082650513412) (lf 3162479) (lf 8781713136357328388164) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1144024265844047944) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 12013142028) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 130849266335752) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405299277976) (lf 1144046256076603504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8389402715) (lf 98416223846420) (lf 8389402715) (lf 8389402715)) (node (lf 1139548161054703804) (lf 122052099571724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100797085) (lf 1116985075893731368) (lf 15100797085) (lf 15100797085)) (node (lf 8523341883) (lf 7822257251347178405932) (lf 8523341883) (lf 8523341883)) (node (lf 15369543845) (lf 1112497972765573188) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 6936669407425293664276) (lf 3244303) (lf 3244303))) (node (node (lf 1384615) (lf 1026927929504596020) (lf 1384615) (lf 1384615)) (node (lf 13490512069) (lf 135805658841139) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314407980) (lf 108856348868616) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473729) (lf 8781713113267584204826) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 891802894763343908) (lf 1335429)) (node (lf 4094009381) (lf 1116999922454822970) (lf 4094009381) (lf 4094009381)) (node (lf 1925315) (lf 107760126033928) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 882786895388639240) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 1071978765695696990) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 1026938372113596502) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 81371846574094) (lf 14430134471) (lf 14430134471)) (node (lf 16443416757) (lf 738671705165299724) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404224882845128286226) (lf 756691608145297438) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 7379472334386467536924) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186958) (lf 882803944261713956) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023808577) (lf 738675003700232206) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 811043) (lf 1008900880973979692) (lf 811043) (lf 811043)) (node (lf 12953559225) (lf 7084387492795500675124) (lf 12953559225) (lf 12953559225)) (node (lf 15504023721) (lf 1112511167039520838) (lf 15504023721) (lf 15504023721)) (node (lf 3277083) (lf 882786896194338836) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 882808889648119868) (lf 2483101701)) (node (lf 3154436111) (lf 1026927930309902400) (lf 3154436111) (lf 3154436111)) (node (lf 6375989263) (lf 8590352392) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946257) (lf 846766893925957640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83417800140907063963435012) (lf 783709907374686232) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 974887) (lf 1080987068958376032) (lf 974887) (lf 974887)) (node (lf 16711950549) (lf 122057803939854) (lf 16711950549) (lf 16711950549)) (node (lf 8389615707) (lf 1071941381091704844) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093878299) (lf 1080950781316562974) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899919622172) (lf 8855392004271011168284) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843423) (lf 90168543830052) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 90168543707150) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 900815592314437678) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 8855446067257749012544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664420122792) (lf 129754385449040) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3260715) (lf 7231862351899992031258) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1543626759) (lf 3359079) (lf 891820483728162884) (lf 1543626759)) (node (lf 16174817455) (lf 963880284506996808) (lf 16174817455) (lf 16174817455)) (node (lf 5704933395) (lf 103366105989132) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 107757508788232) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910023) (lf 1116976279800709144) (lf 1677910023) (lf 1677910023)) (node (lf 8120639541) (lf 1144039662764933220) (lf 8120639541) (lf 8120639541)) (node (lf 745555) (lf 891811142442729492) (lf 745555) (lf 745555)) (node (lf 8658067573) (lf 103362683437068) (lf 8658067573) (lf 8658067573))) (node (node (lf 10551960982613777399830) (lf 900827139132686376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084401006900703232156) (lf 8265006128515753967656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426148) (lf 1062952873400696883) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178761) (lf 108860241657870) (lf 3178761) (lf 3178761))) (node (node (lf 15503581351) (lf 1144009972192886830) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9150666047623862812768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 1112519965682810988) (lf 16040943843) (lf 16040943843)) (node (lf 3522871) (lf 8781532969282489057306) (lf 3522871) (lf 3522871)))) (node (node (node (lf 147336437276676) (lf 3309935) (lf 1062958370958999622) (lf 147336437276676)) (node (lf 417811) (lf 1008922874092453972) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 122057803939852) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 122054381387784) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261038683667218440) (lf 864776894858919964) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228341787) (lf 1144050654123114616) (lf 4228341787) (lf 4228341787)) (node (lf 8389402709) (lf 882803943590625306) (lf 8389402709) (lf 8389402709)) (node (lf 70927023595583) (lf 1062971565098647564) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1581215) (lf 1144006673658003496) (lf 1581215) (lf 1581215)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 1112511166905303108) (lf 134705543946405) (lf 134705543946405)) (node (lf 3358995) (lf 8191048004439824875540) (lf 3358995) (lf 3358995))) (node (node (lf 1515689) (lf 1116999922052169780) (lf 1515689) (lf 1515689)) (node (lf 745551) (lf 3422666760) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 130849265778696) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195205) (lf 7305757420083579682852) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 846766898489557028) (lf 548869)) (node (lf 7181017123) (lf 864793392365174842) (lf 7181017123) (lf 7181017123)) (node (lf 1486246157188972610) (lf 81371846574088) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 103358119657480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863667727) (lf 3359091) (lf 8781713137456840015942) (lf 43433863667727)) (node (lf 1482805) (lf 1035944475614822484) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 135805524606988) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 84664140283916) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253525) (lf 1008913529384468508) (lf 1253525) (lf 1253525)) (node (lf 138001394393243) (lf 7084252369413516525592) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567305452923551772) (lf 135800021450778) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 140203773386943) (lf 130850474541068) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1581213) (lf 878300894926897196) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 9371900847131911159852) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012120989734) (lf 1071964471440556100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227925) (lf 7231862348601457147924) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3293521) (lf 8707863092075386617892) (lf 1597575)) (node (lf 7315234829) (lf 900825487919087680) (lf 7315234829) (lf 7315234829)) (node (lf 15906480325) (lf 12013142024) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 1071938082556772360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1117010368419266646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 103358119960590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 999880487445102604) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 837756401438113822) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 6862999529118679597084) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 90165322604580) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 999883785980035086) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528088969251) (lf 1080971124496269356) (lf 55528088969251) (lf 55528088969251)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 15503794345) (lf 1071965570347876403) (lf 15503794345) (lf 15503794345)) (node (lf 3227941) (lf 8707754996888236507156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342685) (lf 891816088902877244) (lf 2483200005)) (node (lf 61027123585039) (lf 1080971125838446656) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 12012601356) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194349) (lf 1062939679260966920) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 900803497686532120) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1144037459983581280) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 8590352398) (lf 16711950537) (lf 16711950537)) (node (lf 17114833147) (lf 90165322481676) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361557) (lf 1144001176099864606) (lf 10537361557) (lf 10537361557)) (node (lf 103916399665309) (lf 9371954881531346681884) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 882808889044140092) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 1062952873400696846) (lf 3252619) (lf 3252619))) (node (node (lf 6641602578041397330052) (lf 1008913530592428078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 9298239982621621616704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 130849870561360) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 738675009874329626) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3539303) (lf 999906875724660804) (lf 13355901063)) (node (lf 1581229) (lf 1035937878545055816) (lf 1581229) (lf 1581229)) (node (lf 14430150867) (lf 107760126033932) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 108857020432392) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1135033563021803622) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 999897533499818004) (lf 8255135771) (lf 8255135771)) (node (lf 8389500989) (lf 1071964470836232204) (lf 8389500989) (lf 8389500989))) (node (node (lf 14966579351) (lf 1008913530189774888) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 1071960077420576828) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195149) (lf 1062971565098647566) (lf 3195149) (lf 3195149))) (node (node (lf 10920724715757726105608) (lf 878307492533633076) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 9372063014101892137072) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712109) (lf 130850474614894) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178813) (lf 8781541976481743814682) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 8707745998485074772004) (lf 286739)) (node (lf 7181131823) (lf 1008908580441292858) (lf 7181131823) (lf 7181131823)) (node (lf 1925325) (lf 90163376324616) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 122052099031048) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430770703) (lf 3506547) (lf 1071978764487606352) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 1117009268907638868) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 135805658841100) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 108856348885004) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 1080971123422527516) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 9150395792063801491480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1071955127940530202) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 882786895388639246) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1843353) (lf 864785690951942188) (lf 1843353) (lf 1843353)) (node (lf 70922862583869) (lf 8855446056262632734764) (lf 70922862583869) (lf 70922862583869)) (node (lf 16040911015) (lf 107760730431556) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 8781388850795878055956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1062939680603734052) (lf 1335443)) (node (lf 59927477723149) (lf 954870336271843392) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 122057803939848) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017710) (lf 882790193923571720) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465171) (lf 3309953) (lf 29139004465171) (lf 29139004465171)) (node (lf 466995) (lf 1144031966183538774) (lf 466995) (lf 466995)) (node (lf 14430150809) (lf 108863664209934) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 738675003700232204) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 954870333990141982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 7379562406379015110684) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 999897534573559844) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889394241) (lf 846766893925957646) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9372026952319524274228) (lf 1630403) (lf 1630403)) (node (lf 16711983305) (lf 108863664685126) (lf 16711983305) (lf 16711983305)) (node (lf 3424553) (lf 1062930883168305172) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 103362683600956) (lf 13221666949)) (node (lf 130854635823270) (lf 1135012667535679552) (lf 130854635823270) (lf 130854635823270)) (node (lf 1513262256791076936) (lf 98416625664012) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 891816085010481160) (lf 1007733) (lf 1007733))) (node (node (lf 7822122132367603810436) (lf 1008889888743620632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564823) (lf 1080989264223535204) (lf 1564823) (lf 1564823)) (node (lf 1008923978503880856) (lf 806234503185203220) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114816747) (lf 90168543707148) (lf 17114816747) (lf 17114816747))) (node (node (lf 103364630364308) (lf 783718703467708456) (lf 103364630364308) (lf 103364630364308)) (node (lf 139101174472885) (lf 9298275991627431346204) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520133) (lf 103366106153020) (lf 59930162520133) (lf 59930162520133)) (node (lf 3416479) (lf 1062957271447273486) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 1080959577409585198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655336967) (lf 8855446071655795523656) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255299691) (lf 8590909520) (lf 8255299691) (lf 8255299691)) (node (lf 3473717) (lf 8707709964190497603610) (lf 3473717) (lf 3473717)))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 8707863109667572662340) (lf 40134926082057)) (node (lf 1974441) (lf 1117002671837872200) (lf 1974441) (lf 1974441)) (node (lf 1744981) (lf 108859637678092) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 108860241657864) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 774704902311346204) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1117024662070427760) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 1112518860265586708) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703804) (lf 1062958370958917644) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459926) (lf 1080956278874701864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 135802303545404) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 129750962896910) (lf 3326221) (lf 3326221))) (node (node (lf 1333096278779002888) (lf 1008905281906409524) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1477224663142154248) (lf 98416223772692) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 68726792429613) (lf 90162369495048) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 1071941381092147226) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 8191246171619522560036) (lf 1106053)) (node (lf 1342130966965354530) (lf 1080966174479351866) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925327) (lf 103366105989128) (lf 1925327) (lf 1925327)) (node (lf 62129856897071) (lf 693635708220506120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 3408249) (lf 130850474541136) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 1144030866671910996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 16576937996) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 130849265795084) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859659795) (lf 1135014318951071772) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738222026805) (lf 6641602571436743295004) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 846775147242684452) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 1062930883167813646) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2617548835) (lf 954857688331354156) (lf 2617548835) (lf 2617548835)) (node (lf 1441222253865320504) (lf 9150666019036560490540) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076870067985174806694) (lf 108859637760070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 8707709960891962720276) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3473751) (lf 8191237177614407335996) (lf 1089541)) (node (lf 130304812884133) (lf 1008911876090257472) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 130849266098184) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 1062934181702746120) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46731190542357) (lf 756688309610414104) (lf 46731190542357) (lf 46731190542357)) (node (lf 417831) (lf 1035951072684589152) (lf 417831) (lf 417831)) (node (lf 16711868617) (lf 7986610190) (lf 16711868617) (lf 16711868617)) (node (lf 2040053) (lf 84667764260876) (lf 2040053) (lf 2040053))) (node (node (lf 1946378261) (lf 1008913529518686238) (lf 1946378261) (lf 1946378261)) (node (lf 33538661785629) (lf 8855337961075482624028) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838175) (lf 1062939679999754276) (lf 8657838175) (lf 8657838175)) (node (lf 70926084087873) (lf 999889283538255886) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 88255274378863047984037892) (lf 810743599766863918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 9372026955618059157562) (lf 55531042054213) (lf 55531042054213)) (node (lf 16174882985) (lf 122057803939920) (lf 16174882985) (lf 16174882985)) (node (lf 3162411) (lf 1062930884510711828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3457381) (lf 8781713131959281877052) (lf 1543577607)) (node (lf 1433769) (lf 1144021520621748288) (lf 1433769) (lf 1433769)) (node (lf 1728595) (lf 90167939727372) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1071960072789655560) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 1035911486507892760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543157) (lf 1135032459752079460) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 882786895388893204) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372081034554964132026) (lf 999902477677985804) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 8264916051025648255006) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918501) (lf 999902483382517820) (lf 64328745918501) (lf 64328745918501)) (node (lf 3547567) (lf 999907975236206606) (lf 3547567) (lf 3547567))) (node (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821732469624815622) (lf 9372026963314640552008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 1071986461069115443) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 882790194729222170) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152083657170950) (lf 3211631) (lf 1062957272789778500) (lf 9740205152083657170950)) (node (lf 434227) (lf 1144024269602144328) (lf 434227) (lf 434227)) (node (lf 5704818709) (lf 7986610188) (lf 5704818709) (lf 5704818709)) (node (lf 8389599349) (lf 8590589960) (lf 8389599349) (lf 8389599349))) (node (node (lf 1261021641035644936) (lf 837755301926486044) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 1144046259834699888) (lf 1531963) (lf 1531963)) (node (lf 6510305309) (lf 81372451364884) (lf 6510305309) (lf 6510305309)) (node (lf 139104597409980) (lf 129749620490252) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1302681) (lf 1116999921246863400) (lf 1302681) (lf 1302681)) (node (lf 4228243487) (lf 8264979109117012951084) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 107764152664132) (lf 134706081079493) (lf 134706081079493)) (node (lf 3260687) (lf 7231817312605183361044) (lf 3260687) (lf 3260687))) (node (node (lf 12416524453) (lf 1080962875944468532) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 12013535351) (lf 1646791) (lf 1646791)) (node (lf 13429788191944845590572) (lf 5368807432) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522881) (lf 1062934183045595162) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 999889283538616356) (lf 1597573)) (node (lf 3020201997) (lf 1135009370007896122) (lf 3020201997) (lf 3020201997)) (node (lf 1925339) (lf 135802839924744) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 891794094777597960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 3506553) (lf 1071986462277091436) (lf 10134659219)) (node (lf 103915996881045) (lf 1026938375871692886) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 84665818103822) (lf 14430134423) (lf 14430134423)) (node (lf 991351) (lf 846758097832804364) (lf 991351) (lf 991351))) (node (node (lf 10404368998033204142098) (lf 878294296917508126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504365) (lf 8264916049926136627228) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 882795694904606756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023743073) (lf 846761396367736846) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11208532131) (lf 1008913530458210348) (lf 11208532131) (lf 11208532131)) (node (lf 1581245) (lf 8264979113515059462196) (lf 1581245) (lf 1581245)) (node (lf 16712081639) (lf 1062958370958917683) (lf 16712081639) (lf 16712081639)) (node (lf 3293467) (lf 8707745989688981749780) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3195229) (lf 891816085681651772) (lf 4630585349)) (node (lf 7449468967) (lf 1035933476740448320) (lf 7449468967) (lf 7449468967)) (node (lf 7449731087) (lf 12013535240) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202577) (lf 882795691481792520) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980732527781374738436) (lf 878300893584719896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 974871) (lf 1117015862219309152) (lf 974871) (lf 974871)) (node (lf 15101239449) (lf 122053777408014) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 84670985486348) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1080971123556745246) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714816837451367415836) (lf 9298113862040845713436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1859683) (lf 98417297588260) (lf 1859683) (lf 1859683)) (node (lf 3187075) (lf 882808885621522446) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 9150593972437638709312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080990369708572840) (lf 129750358917200) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3309867) (lf 7305649328194964455450) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3408231) (lf 8191246189211708604484) (lf 2617368583)) (node (lf 1974447) (lf 1008916277022687304) (lf 1974447) (lf 1974447)) (node (lf 6107619411) (lf 103362079457292) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 999906875724562440) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 1080990363735162982) (lf 4362543145) (lf 4362543145)) (node (lf 1007707) (lf 1112497969544347668) (lf 1007707) (lf 1007707)) (node (lf 8658067565) (lf 891820483057057804) (lf 8658067565) (lf 8658067565))) (node (node (lf 10551960982613777367054) (lf 954855489308098600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697964) (lf 8855301938875533361192) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 1062952878165819452) (lf 15906676963) (lf 15906676963)) (node (lf 3211529) (lf 122052099571726) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 1144009971319988270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 9298240000213807661152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 129754385612908) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 882790197950447642) (lf 3359035) (lf 3359035)))) (node (node (node (lf 147337511018500) (lf 3441009) (lf 1071965570347958342) (lf 147337511018500)) (node (lf 1482931) (lf 1008922877850550356) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 122053777408012) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 1071986461069115400) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261038683667202056) (lf 878307490923020316) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 67624193450011) (lf 1144050657881211000) (lf 67624193450011) (lf 67624193450011)) (node (lf 6510256157) (lf 891811142845382682) (lf 6510256157) (lf 6510256157)) (node (lf 115457138711704186634616894) (lf 1071978764487606284) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1843359) (lf 1144021519011135528) (lf 1843359) (lf 1843359)) (node (lf 12819325103) (lf 9298023798844391161900) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1062957276212330564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391763) (lf 8707556838504631844884) (lf 3391763) (lf 3391763))) (node (node (lf 3154485283) (lf 1135006071473012788) (lf 3154485283) (lf 3154485283)) (node (lf 876623) (lf 12012601352) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 8590032904) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 846766895268331556) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p37135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c423e826b04e226a452482011436231c57e871715f21b3437648c785021aa4369867291730f8c208802d00320f0c407c8b904863b9c83a8227101d22e6871880f84d626a21f8c419082200b40108019154219342d4859f0b660f0c1ef83f112b6124c135894b101e22e41f38eeb044e41f245ccee1044e41a2407c3eb07d23b7c11390608927441424983e5101d0fc60108419154216cc2cf83df0822006401685a90786075445c83f1220a124c40783e5118e0b940f687b10ea61e445658993095a296a565c4b314b7296c4ffc0df01f9264e45c8019004216cc1f89105082200b42d483c3092610642cf83df101e0f9435b84cf14be264c29c849b1cf6090c707480f9c16090c73644939c12090c73143f19172075401084190b66167c1ef8411003200b42d483c30c9a1adc210802909721314265846d132609c44ff82df03da1eac3d787b30eb21d443aa883110ba1fcc40783f122062b2c5408a9d15621a8c22c83cd0a72124a881d1030a762ad2881c36b0d46150485085850c360f3454c8aad0e5e2aa41c886c7062a1bba4ffca3f147628c48818a2c932700b4211802b0b3e16a42a585b30d4e442245cc1d50b66167c0168423005616a42a5864d0d6e1ae435384210052264c45c84b9098a132c23689ff2213297c8848271144d4426397872314e229d4363870b220f0b243395103879a0edc83182431e9527fe015801904d609c40e58107055626144ff82d905be27924ffc1d513fe07a24c2c985035a06ac4f94985934206bc4c250ef947606b44c649ff8f561ebc3ac875110ba1fcc4ff8a3f147628c4351854121dd27fe1b58391062a0a9437b89ff135a1cbc4cd49ff86560ccc4ff48b98822006401683c30056231c46988d70a821a8c1358271039622e446081ad05be07a43d5875910ba16141f483e72015264e0ea802b00320b940378a6304d609c40e58993144e06b41b581e90f5e1d443f98391062a0cac4f48adf84fe0a9a550c96f03aa440c55084c1098a29a403788d895432a245508a6900de2364265818322122ae2550c6b70d721a9c26385a3099a12dc55c8adf11b22a8435180df220e1d6441890ad0a1e1454289893d15ea0e24387510785ca1e2c3d580f903d202a405c81a313ee0aae13f82aaa20725bc0ea9107099612f446c8a8905ca07b43d887530f22440a884c4ff1219441e55c853b220b39d41218e0ca20703f407f80db016e24f40b9890c950b07b43d887530f2203f253cc6c70dd90fc61f783f114f20f3456583b7150929e654e83b714f142a636990a8a203080450d50ff879a396a2c3c85d11561e2a1bdc37b0c1e108420c824d0c9625bc57686a70b0e43fc534806f11b212e4265825b1572290c391872f02ee2bd457885290d8e1c3287fc5a30b5e133456f8acf11b21a8c0eb82e52142217412a8759134a1eac87ec1ad03d1161e325896f0c1e161c53485a30b5e133456f8acf11b21a8c0eb82e5214207b43a1c85d11561eaa2c3c6a70c9625bc126860f084610643a1859b0c5a2b7c35181d704b6290c16f81ed0f561ec43ac875310ba1e442c383cd154212cc25c8ab911b21cbc57880fd0d8e036c386852512791d0e1f186b70d72192c125824d0b7e18ac2c685890e851ee63918a428e872bd411d874315721c8c87f4743959e10441f18019005a0f0c3538423084200a401084cb097a12cc5448aa108da0edc72d8df3183638241e783cb05aa19cc076815101221dc43b9873f0e8621a43dc90fd0db2180c36b8e6105ee089c2e58214a1fb01ec7178df315e21b3450b82fb1c9a1ba473090f9844e172c2fa437b88421064208802d003244041f190fd0d560774127837b070e0e1412f896f15da290c57a893d0b3643e41e18acf1572132c25e84b311b22a24550853100de0edc28d8e5ea203097c5768a690d4e131c55c90f921ff096c52150fd84be25bc5768adf03ae1a9c351825b14860b7c87c8ab9099612f425988d915122a8403780df079a11640f684970f5643ee4558830a1f31cbc3918af115ea0e1c87bc6c70e1543d6879821f21e143ce6fb8df307ca37d2878cdef044e391a877c3cd0b091e2643d8788a1db058c0b0812d05020c3433382d4854b09fc15246f78dee197c37950eb85021b3418850e985020c2a873c36b072e0b0486187eea1cb2f0c5f0873317c9438e7a782271d1943861be870ca1bf10ac21d84311eaa3d7c1d790dd89420f72436c86d0fff224c3ff44998d4a12623e1c24905821f0c86dc89b0fad0f7e1d783dea1b32bf455f872314911f1644187c48f6f228c3db474780fe1da43a387ff0775435e28490d58ed6434e43d8842a1a30e942ac83ba8f7f0e942ac804b07751d2e3a587bea19f012c1d283bb0372200c3d4c84f0f5143362748672a19722943dc50c9811a42ce85987b8a18f13b421250af808642bc03f4833892a197441990c5914e2222403c8a3100d430e45587d2a1831edc4518764a17f018404650bd87121b1c85550bb87fe084a85cc765216f228c3b8479791461e5a85ac799216722943b950b190e2213c3b650af836e1e9e3b488930f4d42b622c8494a1571aa4291870ca1530e0c189430f87061b4c18750a78d5218ac852c1dd0b2d428e2a0855c83fb0b5c13b81b106560a4a0fac1fd03ea0b525edc6a30d4a2f6a850c5410b052c3e16b82e1161d) (ReplayFast.packedGroup 6 0x1b1c57c89eea1eb1cc438d8af504d226c21a9c35306b643d2886c3910fe61d4444c86b2a21703f445c889e855b09fc15651098e361c7451a510580f62b2e1408acaa20707b435987b111062272880c34f06ae43d64c68735133543c6173869f04ee19f40d590e38d660a4c5118896a1b343645618729146943663938735149942a633486ec901f0e244074f7582763dd257cc6970de11fde34b86c70de11d5e3ab87f68f1f226c3c74acb86f20c2a55fc0db14d9203e03d80e9101d20de41b88639106218a552ca6301f11e36453878c910f1d64443865c950b43ec3c54a638f1a288e45387ca93bb1b4c38649d58eb21f4c16049bd8fe61ebe44d87ae935322ac42e49938a763e224bac0f90d330b04861878a87e302dc1bdc33101f20e44199c78f11361fca0bcc33306f625d41f881790d312206441888082f31a9c26584b912ca1cdc395895712f20df436381790e191a6631c83f10d6e1ae421184110d32259439b872b12ae25e41be825b04ce0e7c3638a630dde166c30346998c7200a401084b3032214f40bf895701da1cb44d489bd12f10fc64be871f0e4225940c8895686f70ccc1bd83f115fa1c7c3908abf032229221f8c02900321a644e189930e4228d426584bd098e23045168a2700de14f40bf818912520fc447d49938052006456384cb097a131c4728a9514ea01bc29e817f0312251c06789931231270e39b871f14a51a6603d825b04ce0e6c0c8839f21d21a6438f89c513360804507469993ba26c41008a2287e3033c4c9437b8d32270c1bd837d066601ec542839f21d2286c12d826707e22752542c5a3096e2a12531c6a90846106401580210c62077c387870b14c62a8633682d4950b0df435486390846108420c817d04b614a4318870e94db0b9454249e98f62220c3c84699954a270c1bd837d06661a644f4807b073e43a4507825b04ce2714100899a93d301ec39589e90da61b1c4708a711542287c0378e3305f60e7c72849e986fa1aa438589e90846106431c825b0c61298e0148021094623724f4c6a906fa1c3438586b70d7200ac00c859b0b12163c536827f039a27a46948267130927a613f863908461044320844b14c627a40d782670c0e34d2536c029004219cc16a849b11bb059c07646998d5218e455f84d511ba135c2e185c514da1cac34c84670a8e112c0378af9184e1b1c3394aa5831a0dea550c72b089629c20bcc421083205e42944a5f8b1e0b524e1c19106f5264e05b89c286f71aa419986390846108420c802d0052264c29e818f06f6131c25884bb14922374552846d0e5a0b7c35280df15f21b1c386870905920d9c1c383830c6216244ea8a1b0ce6075413c8697058227ec3e983170eb2124e3f7839086f70ccc4c9818f0a7a18e424986b90d6e12f4259837b1542289c3968a5e86f70dec31c8029004201bc513872d02fe29c40768981135209ca1bdc6a90c7223041bd872d04e626044704aa18d5218e452f872d118228b451882e50d4a037c22c80fd0f161e443ac875310621ec424b81ed079a075451f89b90c560e1c3874a5f8052008400c817f031203b406789a904e626045488943122a270c05b88e0938701ec7008e2302ae385a4d4c6a9070e1c34387866d04960b52249c6a90c7229242e2872d15f21b1c349870d0dda0e1c24949938666264c4ad86b70c7226a44dec98104e526a64c986c70d520e1c385870d0c56092c35c842108321044016801904aa26a44de8737119e270c29484b7095a12842518a5f07820b540378c27183627361f28c229387233c4cd802b005200640b3817305aa241413f82810662071c4f780cd06ba06ac05a8f84937b1adc35c863908461084208802d005600a400c8a35131a23044de85af098212dc0e586070a9628ec877846d0bd634d433949bd947e106401083df144e112c0378c271cce0b541e684a3146126a6210841902ee12e4294499393261cdc3958a4c932728d43968ac293031b1c37682350de1256e5248737157d124e2ff838313aa44044d443f1840226a21bdc8c10e5a1c8447088e50d8e0e1c386433386f6108c20c83f10666192c4b78aed0c62075435c86b70b46166c249826714860b7c4ad8acf005200644c081af13ee09fc15582a7020e05341ab80cf15e212f43978ab893030dac16f81d50846104403d81e90f5e1d443f98391062a08e430190eb142e0c5c17d89f719f20a9a4adca6912de00ac00c81a3046207340f4827f0f620aa43a980a90f22041c46c806f01fd22e63aa879289272b3c208801914d225bc211802b134a09cc30381cb035a06344ad88d887e3106401089d5129e273c32685a90b3e16cc1ef89cd04d609c41f882df13710fc64e48541129e075c35189bd0822006401683c30056072c4c081ad03d21eac3ac885d0b0a0f344e184b9117a01bc87a433380f60fc44ba8aed03aa124c53685ab15a609ac13889a9149206b416f836b03d21ebc3a887f307220c54199831915f243ac50d480f8a4a05ba249c41900420f8c40783b5117216641ef89930925296e14090a893270fac1f38f55048641fa45cc80f07c619344ba802b0032170456986ab076e2a341358271039626a40d688b911ba256e03790f0917329242108419095e12fc55f90d90e5e2be436387090e160e24294480f87c61934208802d003222e440783c10ac2)) (q (ReplayFast.packedGroup 6 0xd4e3d88a3506a62b1a3d8c9c30f722bd229fc6a90b6a16942d8854b0c0e19cc164870b04a218c21a9c721157107be34f867b215a1acc4678830830717ec3764179916e0d4c0f781790d3e042408388bd119614fc4b28a3505ce1ccc55c87b10306194c33a867b0cfa29f44f78177095e0aac49a8a9903460db4072875183d20b0486187aa83070b9c34f807b0d6622643a8818302ee1fcc482893506da0e4418a831b21d6283a470c69705551ec60e981d703aa2ad43d889c48a7f05e439a88bd06a6232c3988a430a7e09ac4c648d782ba0b0486d87a29197442489048bd831a07ba45bc35303de05e40c690d88ea70e0c498465184ee0a521f8c3e707d63e921a9c18f03dd09a635486c70e1107be0bc826903de0d4c1f8871d0e220644526458780f6385c09d8dea87e30fc4174869f12fa2c04394867714a6161c25d84a914ea2ab403780df22161aca2c3c18b152a2c04281891887e3238438888e486f709fc1a782eb0d2e0aa21a9c269032207bc13481790d3e161c399871d05c62bd44be88e506a62a5425d84a914ea2ab403780df07e203f21a9c2e30cf60d4c1bd80ff01fa02dc06d891902ea251a1bdc69f116d0d4e0378a7502fe06242588947123209ac1a9836d016e0dec4d845878b0e09a40f781790d3e294c460895705d21944516885d117a01bc3a98a270f1605fc2588759125228c41a988310a3642b245ec67b05d21a7c45e485d80f602dc42e814f11f522f607f88b78f261d5444f86b290bb02dc05c88b68ca31c6452182e90d3e12ec2548a27146201bc06f865101f9161e13481ef02f21a7c054858714a623044ab871905d2290c42e84bb0952289c518806f01be03ec328c78b0f261d643aa8831113e1acc3288679092e28ec1e68aa890bb00a400c86f28b0f09a40f7817900520064399871d05c62bd44be88e50b0e1bce0c480ce8b0f02a434f84bb095229d4556806f01be03ec1f8c78b0f261d643aa8831113e1acc3288679092e2b6c1e6859915d107be0bc826903de161c29e86c70d524384386836707060e241c386f310ba0fc4460873311b121764ab873312dd0fc606d82e910ba1a4c37685ff117a1ccc50b83f1139d22f650389b90402263245bc8fb06b2279242ec69f116e1ccc50389b910ba28ea45bc69f142e273c567885d84f2075433c87d28de724a4399893c8b0f1b1c354802b0052006429e90e10e1a1c241b3838307120e1c307862322461bcc4cb85870d2e1a4c48e8929124e24b449280d31272073418b80b9223606bc4908f8506b62452379c69f116e230445e88cb11ae0b9c0ea867b0d66225444c87590ea221743f990a10722234c18a85fb0ded161e891860f0d3e00a400c82e901b6265c34b869301a61bcc4a7895f12da25a44a880b903b2150407c85870b051bce015869700321a4c0e6867505d223b447886f303122456135835c91e309dc34986970cea01ec2fe86eb130a053c47880b5222123c6173869f11e207543e948ed8d3e26dc4f081d506e209e43e948cf915622520f7c8cf03dd203e34f88ec87e308044d241ef82f207bc1f887290e4a290a1f8caf10e6629320f7c26902f209ac4a581ef12f223844078a4d05ce26b40378a7104be12ec4ec8a9103120dac1f8891486670ccc07c49ad935a203c53649ad83a6075c0ea8ae513b21ec63118387049d07be13481790d3e1ca433b895711820b9c359889f0eaa1e4c0f7875380de289c25d84b1145a28c40c480df01f202dc47d41ef85ce1a7c359889d0ea61ec44d681ef03ae43bc554c599147d26b6173869f2205266e44187b09297263439489ac926301ec14086d306251f4e16087d30eb223b644a86b2919f0644134435381be036c498426982f24434476899b06a609a486c43539336252c4678965005600a400c86c704ce28d43998ab90bfa1bcc376910106a61a4c4f78905019a073455880b5035e44424a5cac3158e1c648848aa9157123b688681790e621c9c887894b11da43d24a5c979129625bc554c351128717f437b48eda21e05e4393910d11da26b4134c269222d203e06f80db1552203c4a148eda21e05e4398910d00f600ac00c86c711da26941a891050dee444c378814f142e17fc34b890d039a2b3c4fb8321035e4452476d10f06fa1aa4363870b221a05e447691238d2a265e32486ec91db23b432386f691db0d4c1a8899709fe23b2887c1790e6a1c6c398910d0d5e43644c68a4314a617f436386f30dda0d6c34a84d1101e064a886c179221e4424886912194a61cd4563510d82f2443c86c86c70a7e259451a873315720b9c34f911b13de1a5c37886ed062a0d242fd8a0f15620da433c910ca23f1fcc88ec89b1131446e19590f08a7f05e486c821b00f61cc439a8a4312ae14fc4f290f1062a0c7c8758a068a7f0b9c36386a90d3e108420c827f0d2e1bb42f085fb21de28ec33c86b3112e1d3c42a855d0a7e15043398a3f0c461c2c38491198712126c294510f82f20e7c8874ac3a2322b1c3888ac2a2331c9c38d8b00a22f445c55c872715e1445e39287311585444603d8f7302763a72887c21b221e1cc4393871b04e2444288ac07b1f7604ec76051138052006436386f10d2a1a5c06951118846104457a8af10dee1b1c30386930de1443e0c39105141e25944828325221e09c455c510f8e321c945638ac321e2) (ReplayFast.packedGroup 6 0x295c38d8a4a87f701241fe83fb08ee142c1dc8843908621ec4004a278da21c3250fc8ed0c65286e2ba81cc942f1b9c2fa4861913621824fdc9f7209521c63b6884f10e217d44fbc6df209d2226444865c93df048c007821693cb00940e547a590a21e924f0c54d0be52776283886b907e208203cc86b114a208203bc079000201da4ecc041007637d24e7c0c30f0f224c3c349c5812e048a41ac89b10690c36140830c905b177c2ee86728f1b1e3441649c3806210924dcc0ef019d26de383852c936323a40be88fe935b1b3418649a5876619ca4cbc5370a1126363db8868930b11bc28547e990f61fa23b7c7ed0edd25f609c8080907f229441f4979807225924b7c0a109da04a24b6c03900fd25961ff893c92bf1ab4354853092b7103420489578d5a1aa4293494b881e10242c6864b0c611d3e099874e9223252c2178449088e10c4219853b122214cc206840b08123a647b88f6b09420fcc294852707b605943118f2d027605cc59b4951850e07324a7c03900e9252e21684330a763d723cec87b0f39251e2c6862c927b247403f4935820e24c624280ce924f1b9c493492d820e24a624280a1009e033a493c22f028a17d4492d0b10101248614282830069247685885f49233213c43885f4922b16341fa83de922310cc29d8f528c2b011430a490d83ae4282482d0b10be523ee42788708a5f01441e2452b8a5e105429548f1882e107c29448ed8d520e0c4ee470d8d521c32472c27f018e0bbc154430b80f60a0418548d9820e064a465c199215d1dc6039877111461d7240ec81d080d23063618820916f0114459c07f1153113c42ec76f0fda20a2185c38106151ff603f876900ea1d8644987608fbf229443547cd8b6a1352181c279021e0c0a3e5c27906051ec645588a88f2713940ab811e8eab1cdc3978a170bfa287a3a7c097023d1cfe2ce807e8d8722943fe46b5823e198e3cb87648c2b01f41dc859d8ede1fb44024587827601f229fc80b11261dd225ac43900c202041f8d0b901150d4e44d87cc859f02e432842a791561f7a14ac69f0d6905d609d8f76805b05e4137835302f2108c20882950322290c01684bd0d2a2bb438e8af50d8e1bc4376817506b61ec43034175897e23640c88a43217a24f43a98a1706d21a5436386f1062a1bb435484bd15da0ba42118411121a043c0ba853d0e1a0fc416280b513ee23841ab82ce82eb1a5436386ed0de21aa425f8423082200a400c847f10ba0332016c29515120d4c0c88a4300f600b4153814f02ea061418a8359127a23644fb82e101b61a2405c8830854f00b40bc8353084610440148019030a053406986f704fe0bb434b82a7037e0b3e0e08606805b0a544868a8906a60644521807b059e14fc0168a17050243ac3668349062a0c4c4fb836705ae1a243f88650805b0d4c14a8a89059e14f40c88a4306d20c6c01688d905c20fc4087817f12790fc613c88b30a6601ec7be8f7b1e1210bc26d8453103e05fc39f893d1026056420380f90d861e4c18187550fc500b654482cf0832104403d802d0042006426484b502f60f041ee8a69127a161c08783f11eed14fe0148019020e033a167c0b7031e236214ac35303220a541a9817908461064208802d004200641678929217a294c38c8a490b72169425e84b30b62289c1ee83c1147e18b45168a3114760f3430a83b720c50b3e14a835302f2108c2108419082200b40158029004200640a882cf149216e42d284bd096616c451383dd078228fc5168a310a7e28ec1e68a530a620edc28d905e859f0a541a981790846104434f871914a61b1c1678695097e1bc437688c1062a0ba429e86630b3a28ec303867906ae0d6c35989e511f6225c05a84578e9e1f2c32842cf8d8e1aa42118421082200b40148a2d059e28c423680e508ae143c0f782dd13ca1a5c37886ed10bb0d5c303827f0eb3157c3394457945a0b3c5188459005a00a4210846d0cf61abc34f86630eb216742d386971476289c26989e5076e0b7435988970e9e20b423d80bb030a23ea167c67b0d8e1aa434f84b1096a148451388c10e1a09a433182e9059e16342ce86b3094e28ec44b8457076e1d3c416847b015221722adc0e508b2125a14ac35302f21ccc14a855a91330d6c3034295852a1ec62ce87b0852b0a542d387b18a7a198e36386a90846106444c42958846108420c8411005a00ac01480210a7e169414a90dd0b1a09a214ac75314360da413c86c70f62198c33a86950d2e27ec18b82950d52148438682cf094d0a5616b8a8d09a60a543f8c7cb0e9e1fc41c8429585ae0a5405d8185122120c655286508f631b1c21184110de21bb411a86068eb31b1c354870d04d20b242c486728a7f1b1c2dd868b097a12cc236853f0dd9156e390873306a605e42118419082200b4010801915fa16e42d284cb097a12cc2d883c314ea0f7c3168ae911ca2a545568adb0d4615043428459079a037c1db849720c620c431d875910a6156a1a9c8cb11da0d4c20c8179119623b43d886a70d1616940168423005616c42a588b704ae18c2476c26d02f122f613b867d1179233e250852883071a4c0c148cb84de05e245ec69f05ba438a45bc6c70e16441c3638421083209a488c870a91331c3413487b9870e18c23d8c7b115722bb439a8a428f63256c3d8873114691ec639987351571))) (q (q (ReplayFast.packedGroup 6 0x3b5443891392266175c213821b0af644ee3248606a2733b548268131087e090c89bce51114e429289ac6950de144ce10f8ffea263109c326912f8ada181a438c8711da944b61f19112a257025c09b811ea25342dc04551278f3a1ddc0455125a166084a891c199042544862c683daa2371fec27087d4a23320743b987a10e9a430c105808ca18f1114863511789b2136c2128445209144562a683c293c327841e1511389420f6a886c773011943d62e5819921db1d3440e504b8b961f62574cae907752a46467821293ef11bc1e0496f931a17ca467c7c1103921c68258871119e25bc7a18a91209a089c1ff83fd087210f481f904902ca3f3409d89f7010125be467904b044e43b47a1843d010225bc82450eda09621c44678f43152241341ff83fd087210f481f904912de27de3b590d30eda23ec11389f70bee142c237854d0c72444c81a858d0ab23ffc0fc83f70b7d2a4621f8f42919f412c11390ed119e43d47a148cfa096089c46790ec8ac706842b148cfa096172c467409980aa183c6a68d51082a11142219049207e055c28a8fcd07b244440ec8f950b06026423c89fb909e217a467c76b21a61db447d87651e862a448258227114a443481f88cf0faa0e9481a89fb0bee444c237850b028212147ca51138a9a1fe41fa80170789233e26c84db209214f4467510da0962a443b288a50eda23ec4388227074e1f5426c84db2092413c36f85f70a9a44347285111828e42b2886c0610eca201c85b8639136e08ec886910f8a7a14a2886cd4f1aa612341e983d907c6160431885bb09361adc41648a5888a110c4524a91a0962a44438510b8486084a884c6370a56160424683d8914b412481f84db1149441e26d881c92df04c44b75103833e00d287ad0f50ec944062708120a1ef120433950f582a242dc58050ef8dbe142a438d04b044e21c4876c96d1ca1438e0a080410105438602783c6a1bf11bc06749ad880a14222bec147135911ce2b4857d0ce5119623b83bc813311cc247809908c921c682582270b9621c286ec3f9077d0a76026829c8c3f21f430f50db89b61f5286cc46f0a0d43163cb84e1024600443ea50c389c2271285fc5810df21872857c2f7042d25be09d81411f9a25bc7ca50ad814204a2852ce51214300e403e4f7d8b961f525edc443161f16343184b019ca22aa602a808a820b040408282d48ac7158c2c4854a9523413431d904e9513015453ac243011906a60d4873c936f015404649ad8142033a48ac6d307060c32486c1570f26002404548af805e0332455c58d07bd229e02a8765216e0232452c3a70fa9228e046800b0425226e01c8a90912701ec8764891887e437a3a3c0450e8d1ad602086b4911f10b4544488d885a29d2445c3a51551222622289b68ab71a942ad48838d46243243ac44121b9215e35190a08b0b1a8c2c245838d46160a1dcc3a507710ef61d283bc87770e941dd44958d4a1252428c6a521591ac634f86b08d671a7c35944978d4a125a37fc6a10dfd1c06350870087b30e9c1ec43d1874e0f421ebc3a707ad0f561d383d4852709dc149429784ee0a5a1e9c3a707a5205614089ac8ff3110c48a47e58ff21f923e3c7f90f8d1ed63fc87b48f2b1fe43ca47ed913620523c0c89b0f011dfe44d877e8e9b1fb43a647c18fda1f023d0c7ed0f411dee3f6877a8fb322943ec4015914a00523adc8510eb5019642880649073214441c482f90a220ba42ac88310ad213e45388888e83229c3a04849914e215204ec8ab013920ae42788ae8fd7213c3f5474591261d12405c89310151f5645187d48e7b228c39e481b914621d240cc8a310911976448865c902f223c32e481591161972409c88d0cb911964158464880f206420347db902e101a3ecc815080d1f5e40d84068fab204c20342c18fb60b023c1c7d905811e063eb82c08efb1f54160409d8efa02723bfc78101391d6e3c1809c8e831dfc04e40658eb6019200ac74100291d363a680148e931d2400a47458e8a005239ec73d00292bf621c90be95eb1aa487b452f875a14ba095c07b0255049e03d8126825b01ec096412f80f604ba1f0c3af07c10f6e1d783da8e131aa43844af185c62c3a189c28106250c4614083108e171aa4385412980f604a2236c3b108d90f061d683c08e1f1aa438742a984fe0aa2576c6ab2149165e355859683fb1a1c0fe43dd875e0f722a5c3b30a950efe1d683be878f0eb41e343c5875a0f121e1c3ad0785129e35684a690f71a7c5ed484d90f6213235ac133012e1ad4041429d85aa041414e80cc95d31b0c3af4ae588861092563c16302c20b52561c441119d21f6427887c8ae315842b8867295731bec31041a5834a02f23b3c8a50ecd2ad602681ca955b01841d3875f0ee620240398075011602341e980df06ee07545484aa9808a08b42ac87468ecf1d9c552c22700fd2a662c085be952b17243104a91929e01cc3a8c2e50ea11d0e3a181e8951b21b42f94a7d87ca011453e8450951300e454447638fda1d8a544ca7514fb208451f807c94eb0fa42284a718dce1422534c05b129d07ee160865d218a1f520e8c1fb05a907260e8801d0391294e00781228fbb0b043fc87dc8f3322943cc4a4d805e034a524c68b0ddd290e3af8a3f914a1d9a51ac3ad00a20f0a518c6df207925be03d896e861f0a041874a2d9472) (ReplayFast.packedGroup 6 0x47162e585f688d3453c23451c388761f528e0c46d0ce546fe1db8a3ca37b028409651bb8ebe28fc85051b987820f0c2b0913ca36f0a1c0dc41bd837a00d23f2c5750a5d19763f2865c834b069439e43d787aa0f5c21a8494a36b1744109518f884e463a8d9c1d70e871d0c44151b18d221ae456f51af809e46b621391ab890a0f028d4c0250399469e4ea87ab03d9469641690c6a34718cc2cc8636a3431f7441d519fa166023a8cec04d15bd466e03482d4a333126c2365197811642e403e5195812604ba8c9c243011d46462eb90c780f6431a1c0c3811029463e2bd913aa31b0154039503fa07e01f28bbc045154922ae22188aaa2e714dc28247498e961d228b7c58d0b7d44ce2ce8464a25b1e243b541a98352030a885c163102942961d291788d6b055c35a504d887a055c0475049819a1a74067503f8b3a0eea81ac5db1fff17643394f95812e04cc3c94f4387aa08ec2c086309dab1b642824e51843e353a6a9d0cb1a9f17440cc910a9603013c1e14871875a109c21240d78ba21f6204cc0d71daa02647a14419809a033a04cc419207e394404c88711a9e354c5808fff0ee628fc4b690a5043605047ca8107226619342b781f9009a460c2df85c503961a3c23f858b095a009433983dd0bb6102489f4fff90e21934544904d0bae110c2c68631225a08ec8248d51887a26da580c8711ca2106481f8d51206a0e9402a80390132353c6a991791f2a2c047ff916f209a2a243b98775147e1b0c3b0896d077606b403a516f8c9a175c221858d07be18c4011801700d2019c126810505aa07d406682f10b8544be0f08074960321c47288d51206a193402a80390ade07e458085bf01de1634039904d0eba42dc8bb4d51884e15b489b83c31ffe005c8b6912e9263013c4984419a2e63ffc4388d511ca20eb4213856d22de0f0c1df821f209a0064027846f12da175c7ca876b0282434c20c51739ca221c40d19137206a0f9c8b95137884e44da8c5c23b161f175c2218647161d45c621e9170a31300bc0e55177887e29d289bc57b146935466a89034956b2ad415450df87aa14fc57e40d787ee45da068c0d700360342580c8710ade2c027e6c96d1486253a580d0df209a0e948bc8f95009a394401c809910e208cc89d840d226e033c2378615077204ec3fd8fcd216e44440a8816523122c0289bc04d1ca2015401780a103963f340f0813b129e290c85250df874a45e47ca804d1ca2015401c8099087e090c89b808d02761dcc7e686c30142437c1dc5189887a41228c3c4ef0ce545de8bb8f42a30b15040eb85830d0a217c424855ca30708cc0fc9181809a072c01780cea2ff0dfc40a517d8ba21f528bdc13b024144ee2eb8233227545de81f83e31daa0fe481a91731aa339448bb821f12da1d943b48a3f100e1d843ff8d50a2f3050423b8614a2ef1dcc3ba8a3f22eb1b0c3b09143a28625b28b9c8711ffe15bc8b9823b048641342eb8647046607e40e4913f0c0a102434b86f10d8e18ca8b9c4391ca2016c01c88710bc226dc89b87730eea1b0c3b0880b07760ee40398a6907a60f542a0868501be02dc172855d01f21e5442d4935809e24d28b8c157011545be728916d843e45ae4b691698eca458e85b8a8888d30eb41e183c1084a15942bb846909d619ca8a6d0b915f9228e3b687650e9642dc451513988ee0ee2892c73d0eb1445e892808c8833191c88b8418a25f1fe482647598eca020a04cc0990eb2394476a8039227204c44388f43225e020c826876d0eca1d2c85b914ca2bb0fd41e1514d8bae08cc3248fff0332458c5ed4099a07e453482680991e852296028857b078d10668ae8602813321c42eb83a71ca23b5401c9139026210e404187650ed21dac51f876f216e201c3b087ff21a62bf45808d51047640d432483ad084e15b430186d9013210e4728805b1a9e354c31886330b021b1c1ea83e30b1244f41df409982a2201c43885d70262106488b850b114a14242e985d50131453609891391ca23b547a1912f80722a2485c80828eb33b54897914d206915ae2b58758a2cf0e1c385516587ee21d28b0c55d10aa204a8a6cf4322c240fc89c81311ca200e40418765216e1db43a58871151241342eb8649088645347ff81990b1a18c48b1c23b217742ec4db514da2c240fc7289139026200e40418765216e2a24826844310e219242eb914c951310fc5445161a27204c4728803901061da43ff87610eca201c85b8a3f1aa23d0a8a5c409082e181a6a8ce5100720f9c1dd805b1a9a354421c8afd0482452c534807307aa2c04121823d03ca220c06d878390c61e0a8adc04f0ada457a897ced522b63ffc0cc8e51007244e40988871225e175c8b0904ca25f21c42139163209a192489751639daa456c7ff81991ca200e489c813122c33d0c2e8824301064304109515f890a0f1a8aec6d90a15456e0288871084e15ec8acc3f90785455e1d2805b07ce1d3440283b8a2ab175c89d5139a2723d0a8a9d131229f176c2ec913d88fa120c33951399daa44f481a9139043e453a8a8c4e10245453e09890a5147e39447ff88710bae086c6a68d510c92452c81f8443229b16340fc856f0c5a16f40e486050d8e1a44378514b808a10e41f38aaca293136c28351478ede01f28a2c4a501d9450e02283e714d245060d683baa27f19342b78606a27b)) (q (ReplayFast.packedGroup 6 0x496e37d851e923b2474041525980c20f4a92bc4ed02ca14a292ad0c301860c8c285512b89c244aa929c3eb227149461dc88430a0d493e42e8452a49b00e402a89b70116253c039837701b6492e0ea889aa493207c22752478eda1de403f92458002022a921c5cb042d48560209214a483016c1e9523f91820ee291ec13b2477011403e523385be48ca91cc29714c603ea91bc1d703d518362d481ca8c0b1814207860ca46b13b4095523383da26f64de8396a4631b243658424a45f013c1f991aca45b005c01281cea457136c3eb522987ca113a913c3a507d61d1a912c67d0d65488e36087ca95eb0e1c3138af4a43b188c387511f81b61ac605c80f8872b1ca417186b1223e0e528fcc43308a2481c04651d98d8e1c324cbc4db132d43460ab84e523ca022a424c769147e1ffc8688849077546ce0219183845a01fa6a4c53509b6147260cd1f71119038e04c8d4901c6393c1f18df1236639540228099085a0e9460c87ff104620143b787fb00fe01f4227821b043e13dc71e87d50b8e44fa60cd1b31caa026489c8e1b020e306289dc53b0c7e113260cd1391c3601141dc846f0776153421683a5183217448ec821f1c7a460c0988e0700fa42e48e84c19808a0ee42388475077615342168c19182a0e9472b91f9227645547038e3d0436154c03f91d90eca175485b880710262bf41ea8863047a160a8d9c099085a089c8d951d980fe1d9451f87d5104213cc22751b3808a026403f8a3f104211443208e58a2af171c36c8608a29314d48a44cd38a6a14ec62fc64310fe218643088350b06195c24a4c5b8336076410949fb833206760ce819b08c1212602d875f101201cc03a83d505ca46ca3d6c9fb11051d0e02d84db23b1196e4cd87ce88c307a43d6855c81c747b401f83e301c63b4c8528f93020e11844108a3f0d8601f403f83bb077204c4113821f0a9a11bc82191831ff91186227853b208d038e1f1805b007e0e9466980a901c6316c62f84610d860eec1dc868508e2487440f8823100e1d841ea83d300e601d42a080df05ca03e43c589a9110e220c26f80d688c3016c01f875f10122084039807507aa0f4c22780df05ca03e40eb85350f161e4487d899b10a212540f484610332455a071c0a900b600fc1d287430cb628fc361807d00fe0eec1dc821f0d0a04ec27f847109f6113c3ec881f0ba6081c403855d002a0f4c429827d01c6027232dc05b007e0e943af8809104201cc03a83d507a6113c06f82e501f21a8c29a878b109243ec32d849499a7334c74f91390ffe208c90ec44f0a763b72669c03f074a1d0c8528cd519a63e5c424864d147e1b0c03e807f07760ee410d854d09f6181c2e387d88e87016c01f822700fe1d943b48a3f100e1d8441083d500e601d444682e50c7a1d0a90dc41f0c0d212602d875f10122084039807507aa0f4c44680df05ca03e40eb878b0f22266c0f4821f033201fc3b2921d0e7a118404e47ad90921eb23a1c1d7074a089c44587430e8d484e2f583baa42304c428450f7891243da907d201089d0426084810305a944a6894875c9a93352490d50afa19628fc2e582270fb201fc26c8005215e04b2905d0cb147e172c11387d9010201fc0898005042d3526908920b1a920fe4768520d880e434c28251e9828e05948564d49813247b41f1803907f2351c6a192231a92483479f4d499f92028401c9213020e350c6a48d471a8a223422786391e7e483c03f821b044e087c81c8ffb0ade1834303804d23061b242ec904923d1488e6a18d47007202a42c38a3f243a208444652218ade460a90ec03900b61db43b287690e96201c3b083d307aa29a490e8072a43f1a9c2de4fff8c1a181c3648ffea43b037c0eb82e501f21e2c3c889a913aa266c17e81e9043e066410882170c2e174c2c1520ba416486e1fc8e4ca24b087c0cc9124a4331d143b452178ada4552905d20b24230fe4819520ba41602648f683e307f23e447688d471a86484479f920d089e483c90ac14100f9484e6a18d47026201f451f8821089e483c79f52119a86351c02d83a70266025c03e87650ed21e5c403873d0ec20f4c0cc819b00e6037c44d82fd2185483e02d87650ed242dc4038761136e022c1e9807300ea08f412080e50a2a0b9446b520d80b6208440f8823147e42dc403876100fe26dc04583d3043e08f412080e51135482e01c803b1d3d4826894881ea40f1dec41452058faa207a901c09709c243d2900c763105147fe00a87418e821df2465c21f119547f640a812ea3f715ec11983c7229e181a8f6c43323d906de0cc81b6a3f3018470351f79016208a8fac5f323e742c403f51f190ba01fa8f7c4e10fb1443e222910ea3db10b47a051eba34212528f4c47f0ce5479e2eb8632a3cb1dec40e46298c52109230fc61f0fad478e1b887c281af10dc06b51e18ec601d22b2c4eb09d215928efc4eb0849477603084390115476e25283dc937300fc1dc89b900e5476626f84dd007e0f9c1e9807301be47624dcc46f137147661dc83bb07a60f5423a8541106546ae1fc91aaa38f12148e351d78b96084a1c0c12d070204a28ead0b723a1474e16e86b0a3a3090c57e51cf87ee22aa8b2c3af22c9473636983830e15432612190c91a9d44e602491388aef13c427785658aca15dc33951cb8436090c8e4cd4f21662bf28e3c3f30781) (q (ReplayFast.packedGroup 6 0x2a740f3c0df01f1021616b83930fea22043f787b1054e1fcc3d7835304ee4d4c4d088b104c60954135896913922b3c0ea81e7010a3cf466587810136449495d81ec83cf00e402181e6810b090c45880830eca24343808adb0ea6284c0428642805700ac00c89f3039a4d0c1308a3aa6ab0a9c3e453538436108c20893530c9a181a9a9c21b00f600ac00c935526a6073c0e593571e0a3fdc1119059053e3edc099890904ae0d1c4e4820114254d5e01580190436073c0e5807b044e089476e8ebf053e3ab49ab8ad706b204dc48453578bda09bc5675355843e08847825353a05e089c7675343862e4d0a9a8c06f03d94d3e0ea81e8a69b1a0c328534b84c60e4c16f8968a693284c3a98adaa68f0bac9a2c69715bd4d0e1978a1321d62b5a876c07b21d94d0635f87caa67f0e1c387533d9e92055c82a533b8d162602042c5cb044e01fc3b6876511f61e5c2fb86bf0d061f2c32884e12256025c0425303805600640e7826303990fc61f890a0a1d701ec1a690eaa407011c9014a538f6e1e5c10a8211080a294a8cfc43f233e353a310c43f0c414136903904c8f4f209c229467780fe0e563d381b8810f19dc1ca4085810a021c39e820d0fa91bfe27093030cc60202360c6c10dfd46ee01c8055237601d24dec1a3038626f451d532f847618e4139411fa65e047a02fc05d00be1e02199c333072d42ee3b290b70eda1d2c85d49bd85be26f40f4533185e20aa206ec0dd26614ce61218642a66f10e43ce533582720bec041833f0fd21daa999c19903654cc606d9325265f0ff404542658846104417681bf04722b7c132869b0d2e180a996d0e906220b1432f8adea65745a4850510586864412876c37f21d10816102820921d94ca6006808ca64f089c04153258136036c08f52bb80ae4aea991d0b7103e4bfa954c43d25514c5602d83e9262a2232987c2ef0549115e3be868708ad100683486391e9e39843258401261d4c8622091128c431884046530f88664c3c2294401880241a2987d07500aa4c3c40f52c585f6085a435c86b0a1148164db81d500aa022c01c807301b60ddc962444da40a113298fc7450f76085a472c69111c94c7677282232071279600b89e48c431de443e8620a63710fc0465319843e394486090e2a62f10cc02a8451262b480403a531380864c4610f807ea61f42dc53a530d8dc60cf2985c7730f3f28fc90a44018a7641da008c4010022100c98382fb0f3e4c263a58216a60f0bec09e8122a60b0a7c0e353038276047a2bcd0d50101159e2bc85670ce54c069279214a5ff14d42178452922311444888454a5fb090c94d52fb886210bc838521b881a486a97cc6e70b92247297bc4312272230489d52f584f20dcc3ee52f383ae4bba978c04d053e07340178283033e0a72977c5410b094bb61a886f6a5d7103427891b8a5d310c431e8452938701ec278830713854b7e21c92dea5cf10c42284f438b92173c8b0479d80c242dc4038f430119101e2e5822505f6101c3eb879d0e96048c0079242a5cb01e42f952e3807e0fac1dc52e1808a0ee296fc807216e018492c808b091a49a296ec055249a06b44a74c5b98b6215a96dc05b07a94b661ff822d0be5478e8f18fb090870ee44218504a5af15bc30252d58a12451c42352d38d72042426a4875875e0fcc43a52d1a4ca02028f1c4331e3128d68f182168d630fd451a42b185b61ac207fc0e510a103de07f82b101ed4b3e01c92bea337019c8cd519d81a2028434882f1233a033a966c04100fa217494152cb871204ba964c90d0ec94b1e1f5805508661d943b490b70ec2023404580752542036c1bb81d5258b0b944ba52c382722432960c10701a14afe02a8433241f483c03952bd80b60f9c03952bb80b22752526c04d149a073a5bbc8ed16ed4ae632d8296915322a403e4ae5875e2b9295bc54103f544862219120a56b06b40d783409387270c09652b387d6113a8d4c01723514ac602680d3255f00bc0e652ad88724962955c433089d4aa60ab8aa8a54f08a40414b9d8d2a1bb25b4c52307121c3a19bc69f05d2036c3c0433188e601441e3432586620cdc1928b9c962f2da45b58b17062e2c6a5b5cb6906360c845b5512980aa44a403a5293812e0104949812296f309fc5bc92a716de0ca458b4b7198fa31d49528c47085e022a5b4cb1916d20cb45b852a796f20c8c1908b2296f30a0413f8b7916d20ce458c52a5989e31f40ab8c4696ff4a945bf8b6f062e2de2952d2a516e20c8c5b552a5863a0cbc5b447c58f8a1fd2951c03f15d24a861f5803f00e54a7e022807ea53b10cc046529b88661dc602a877101194a6602a805b195d4a5e40f8450921b1e5c85b843d12194a5602a80611be940fe022903e81cf039c01a43e18b260f82949c79d0ed6020a044c055011148ce1b581d524654a460ea90e6a51f10cc047528da0ce055c7a6528b88661142944c8c108a14a1e33e91d2a50b011439f83b8a50710b42285281883e105493fc6ab0d5218b293ec05500e949ee03383dea4f301340665277813e03323a3c3a50e8d49d620d8421059a01ac4905273a09a49c685a8792a4df006c00b80eca4db1d9403f526b8b9210c43ea43f180aa0fc2934c1510a51499e0a0921524cb4354283526389c21422930c4db085e1f6292fc4ad07b9497603083d4a48b28fc85b924500f9) (ReplayFast.packedGroup 6 0x1d2c39e8403042d021e3a580869563016c9504a9d885a0fa496d4a8182920c140b181269477059427681490251284e26d92668b3b167487149c9a16e464a4dec3931cb126962f187d48f3b0f943df439387263b72317d04b10410e4e1c9903d0c5e0fac82746cb847626da317d04f072640f41d289bd134a411c1c9903d007e1e7441086c3147e01f4971881f216e1b2c4e4853d20aa18bc7a449c989fe140c1fb8bd08d970e4c81e879d10421b0c971846f007e28fc03e8131020e034434b86f1247a1b2c36691bd1fa526961c9903d007e1e7441086c307761534971846f147e01fc10d807d0262208c3b0805b228629a4950900703c203bc05b91811f311e764d2879d00b6411c02991648f3b0e4c81e8d691ada1e744e48fd31e9210cc945803f074a48f409d84e10eca1da430a87970faa1d843ff868508e2178c2a192a100ea4c9417285fd0f161e4444388810b9e190a4e4c79d13923d247cc80a1028e15341c9903d1ad235b4945863913e6086c2f590590c0a486c856910b025927ce01f92c700fd27261c990a520791e761c9903d074a1e744ded1791f311e763ce89a5a0aa242621789088f3b0e4c81e803f077620143b7879c934312841fb9120924b0ec44d248d387fa113a215d2e511190e4e21590591dba00e4552809911a6411c3b68765147e21f485b8821124a0f8c1c9905b1e9210ac82c809925d214cc2e4863d0862234c8238055011605444b492ff20a925a622084a1222642fc29543939ade35ac22191210ff216343258f490942008c00b8053086602340458393047605447e982910c624bac09783830d9e1c32492ca3f1042234c823842b20b20fcc49c892520b524e6218863d08a124968908f49094210cc82a89098a6a113a469c42b20b23b7401c805b01320fa421688d300fe1d943b48a3f100e1d8441083d5248229a4039888d089e160424681e101de18e431e905b07f214cc6b78d6b0b86133c2df868d08fa1584339853520aa3d2422284eb25bd234e215822720b122c625483da914b0e9c26d84350fa910ae2b6842a8feb013c8af442b8fea10ac2428f988f3b3b74850813b1fa611a627691e8885702643ce842b208e10b4234805b007601d40f083f91dba050490a92cd0eca18e440385bf0b024b6a3fac42721b91e76234875d100e10ac823879d20b6026421692db0ec2208c85b888d0c2e2bf47a4479d88d210ac8238099085a1d743b088230bae113c44685350c724154222879d1e911ec689a83be8c9f111496f44698856411c1f4904e88570264234842b0882415426d85350f62113c327804f0f5e3e6476e846f24cd1ec62348f4900aa110420a842b1042207c51f90b70726022c7e9815122223b7490a8f9888d311a476e464f884e0f8c2b683c288d30264327846907e61ec400b804f10ea3e6482a84db24ce11bc3d747b1884e0eb46b78d6b078246b4237914f1f32109426c926688d3109c6b78d6b0a6a41541f98875002e11a41e047af884e0fcc3a9c56d077d19de00b88748c9f008403d8f491dba3f4c02a813b21421d9485b8875072518d621388a48c5f10f402a808b02b202341bb803f1ad235b441088230d861d8403a807305ca07544ea878b0bfb44e407c442387ce4962210c4a1099d0e4e82a933d06a710f40454333a3c22012185d12722550bf626d91c2852b0d348bf42918c6a105c31742658142049a07fc3af00d2440a063c4a30a5102be38788ed06fa0d8a042c6870ca1017e28a80fe805700ac016805f15ae061c0c889090a022ac202fc02b005a2b5c0bc8a3b0e5a1ca456785b515a500ae9a989a105224d4c4d0805f046200ac03d8fd3010a284c17e8f49047a098c1339303137a25a2042c07b26a6268402f823100563f4c7a4842121da43a418589c91272090c99e905b0a7a2222015d3531342017c118807b005606fc4b48085142643ac88290e906220c2c56b8a3b058a0d9c32f8939066a0b7c15489090152031c46980db066502169a989a100be08cc03d82fb1d7e3fdc2e5826714760c7418d89250bed017e9a989a100be0c5411c808514764d0c4f991b115a60994509831d15ae17f4057829184aa2722132c07b265902be18a9353134209944b482e70bc2108c208807b159e180c87582951426227417d888126723cb2042d35304ce268202fd3531342017c1338a3a80bf017c1b4836f2691017e9a989a100be27cc042890906aa3b748038043033219da043c76d00fd0216042805f13e64d4c4d0934b0fe61e3c043813b1db9021e1ab8ad70a062a0434e808715a60bc426284ad0556234c54e80a905c2079a042c05f26a6268403d8fd31f8e3afc11a804303323fdc0dc87a90eda460a02fc38d26a62684458807b04ee0b5c1c987f30fde0d4c15380851a2a3f4c7e38ebf1e5a08d4021819900be3fdc2e5829112121d4c56b85f721d621a4509873d0f9602bc32786508ea70a1c36c868306c2194417b80af263d0a461a5835b14264d0456b408585ae0e4c3f9911d06a609dc9a989a11162021476e8e99192a3b3c11a805f1e0a0a44484835b15ae1a0c32884e1012e011c87a84331df50a4609882910ca2474c05d80b515a62a0426288d285230a1c00c80290cfa1a241488ad315023ab4380c4c50199021616b83930fe61e3c1a980850266194433e868915a62a0426284ad11a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b842fa420ba4d6207a0f9c20b198507460f981d0a1db029409741c58142052c93c41bd838a06f2875c01b23114346029912f13c9416617d8feea0ab011409d8fd1200b43540414fd189c204ec2844365873e0d9271ac14502763f425f4c04502720bec5f480829a1b087c1119004998f138426d8e34997710c42168e6c994f14d429d8e7c99470e7c4de4c15843e34ea2cec59d227121668f884508f8f06648da465988123052329c43724810cee10f8f88857313943ea4077853e29340e480ef03c201da15bc4db0ba2470a15ac64d25ad0abe0fb90d084ef1424108c4e109b63faa0dcc5090a1a0ff41db844e80cb03fc65980ff0b4e08cc6518235194e086c2f082b9055e09f415b82b50ca6196413c827b04ee01141d2807f03721db43b28a3f0e961fac39e8821042e0844607806507fe09241db844f08a21f1c44286430e561cdc19d47b387ca4a0a032c04500fe1da43ff876d0f524a1497183bd07ca01943d9885903da06cc2ae4c9f8142052c026829f01a93266278918691830ee4460845497fb041c93c4b6d90424bfa4e7c3fd0a11169e32680ff196603fc5fe85a7194e0fac1d28d0d139e051464f8c990c2a4154050814708de328c20cc1070831169e07f8cb30b4e309407f85d117fa0e941f58cc71a1a273c6da8c9f1932208423492611975169e07f85d70c9a343464f89cf193202840a58bfd04ee32cc1f59059243618148a58b6d215a04b41a286310c660d2466382730b4e42f429d8ba2a0b303fc13d82770a9a15bc82c8ca296db32cc050814b0c9a486c30290ad025a0d24663853b04ee095c0bf81c916da087c65150e9a49e01f286ec01f0066071a868c2990391433e20a812895bf1a6c56f50c38d56487a85fc73d0eb92ae621d8ab8a0b7229440f5059843e433a82ac04500fa1db43f5827904ee08a40dc833f209f153436c8604a08f0a7c0e4503d84464cd2803c22f25f13fde16f92909fa70b6c91c4f99808644927a4c43d21a13b761fc91b8815f09a40574b6b8486467a37fc13b0dfd0c961928b6a9cb30fac95146b589ca1ad26f1c1332525375e16d911e9b8710bc9154db5886244ea448c4371121108e21c84229b4f13849834011802600426b7c6790d6525f6117897c9adb0b2c93a4d6b846644fa3bfc27d0efd027613e809c8eb709f43ad4465809211926b4c43924b91b061ba86c087c3110c1f04d65809e46aa6a6c2dd244934e61ba922299e313a48cc4ce1809e471a661c13721852a3654683ba985b0d3c9a345638bba158a612c1f11985305620b8608981f09e413d8c098ba2085a601cc0308a12ad655a81c8980723041dd4be98eda174498441b9808a08a40dc807e810f021c72841b98eda1ea40dc47db90d217da201c613011903fe07f89cf19c233c460140ff81fe100c0f88045074a09f413d8d3881ff343420181f1184a30243ed8469184230b429a84db01fe30540a2923b0ed6434c28486e3187903fe0a380a100f62fa421f83a504ea09ec54080ff181e1744121821f152134e602a87450eea2a2268ac53724b503fe02680fe8fb710cc02283a504fa09ec03083e50e7a2fd43fd881f077213fc2274403880633c468689cf18061f6c6044cf1886601141d2827d04f6015439e8bf50ff6207c97184ff25651f6e2018cf1008a0e9413e827b1a2a1cf43ed926c9a2b014c0308055115630823edc433074a09f413d87450eea023404581512222136410187da880734344e78045074a09f413d8ce11a02028468a81451a9a28ec6da843d09b6309402a873d0e8a1d943ba87db080601fa68accf1074a2fd402980611156364a686c13b247a198c61b4cf199e204ec0a0813107c601141d2827d04f6343439e87650eba1fec40f807f25c20eec27f92ab19c2340461280a1137201d402681ad1a4d3436030805507ee3082678c3e3074a2fd491d89cf00aa1d9451f8c2518061e5c4108909186e30b42348c08986f09f413c915097eb09f413d8045243248ea3dcc7b90c5907c60f88dc28807080c04641f18806322468a8c8903e2360c4e78cf1008a0e9413e827b009a35a400a873d0ebe1d943fd923b247a04c468680a1186e0fac4dc49cf808a09f413b921508ee273a56bc04d260923ce0229133242907c62018c8904fa09dc4798d3903e233c4020921502821da43c380c308de18d456b48f38806087c64441f1880632240f882231ac907c62198d6b0ee6322461b80550116054401c814d053e09f413d827703e201f4479921883e30a7c5fa82750276343405090ad04ca2a0493c86d509de0404082847303e24bc26b5c40319122fd413e827504f628fc90a8cf1009e30dc02a803921420054098813b028a0e9c6868d651b4e01ec0508a81043e34e407fc29f01fe041493c4d15843e34e256bc2271bad100e6448403147e2b5a201c8210806375c2198de30c822b6e29d845288073224219827904f6100c2e3841f042e1d2c3b6924721c601fc040815119e2001c09890ad0fae044468644038c9a32242018adb0eca3454644827d04f6109c6c183a5008a1cf46b4c055186d34563b687a90c0e15340dc913f1a7106e613d8277008606e256dcc8915af25b461b49cf8282273c3b44ad3874a1852567c433074a09f413d805507d600fc228874d1051100e61b80551912086c13e827904f600e403f876d0eca) (ReplayFast.packedGroup 6 0x172c7b28cb7196607e4022807f0ed21ffc3b0876d11f61d1c2a6888b0dc217d431c863b1ec645bc7aa805b00b201cc78980ef233d018e022807f0ed21d843a3854d1116018c69e93691c86349c6958055129e4dcc88f81e10c9645bc9b6901480c7011403f8765216e1d1c2a681f900c60e7c1189367033611fc1c7843326ca4cbc4db438f911601146e5864b071d11fe0fc807f0eca42dc3b6874b1cee10cc9b2863904e608ec9a4419b83f21d1c2a6823126ce01149b4819b071e18e436f8dce871f01141cf807f0eca42dc3a3854d04e608ec4db843f260645bc9bd419b808a4da43a3854d03f24d9c9be4063808a01fc51f88210eda23ec3b292850e8e222c1d28d410336018c1c78dcb0866113c27989a480c7011403f8a3f1042018c73b85332555066e022888b00fe1db447d8d410ed21d843f5928508de1d1c2a683a526d2440c04c805526d61b840cd80ef123a373c026847f0c7615f41438e351fde0d0439b9054871f01149b5805503f201fc3b487610e8e1534445860f22de4db46d88dad21024d2c11e92c7048203c444d419b8dc201149b4936b01de01540fc807f0ed21d843b687eb0eca4a1423787470a9a222c1d2860f22de4db46cb8d9303362124026847f0afa0a1c81e9378833704fc07880b922a20d040cd838f1135018e022888b00fe1db447d8d4103f228fc41087650e8e153494283a5220639dc6208c3d08664d9498389a51d0613648b78e6f00c6193c73e510383f201fc3b28807216e1db43a588fb0a9a4da404c85cb0dc217d431d8e7522de399c21c91dd1ad24ab43ea8c5b01ca146488988649a8318e432593651b96440c04c4d3d808a4dc403f84330eca1da444590b70ec2392c6a08d3d00aa4dac03a89b7258e022c078924aa433486456b537d8b3a388248ec6e1008a4da4981891d0c76373a9b6c04526d9247673a85cb1c4218ec48e537b8b3a21260228fa51c4210e4424896ca6f30114719936d1fc14dde5298ff0a6d319049b248038ab2200c3df51f1a3e23cca48ec6e1027e2472975c59d1e250166022813f01061da43ff83b90ec21db43f58765074a4da402c5227808a385499a92270c1e01fc2a692eb22de3d7299ad3071ee1467e02680450772467c23782870afa4cd4792516f87ee45ba0b7c38502dd461e31d9186a6eb11a47a25373808a25b44458d271a56447c8115371911640929b7ce151e7a1564913536d887221229b5c96d148646329b4d15101e202e419f819b06820da444d4dcf92da1db447d90f89b9739dc6e58dcf212e447c4b653678462411a9b2c43310b14cf611d8d51203d447e21f80550eca1da485b87610116023499e80728f8701148f9428b84864d2a02cc13f008a08bc03f87690f0e1d843b6874b0b9601cc005800900ae016488f8217017a0dc414587c2a6c701342be53618b9218f42fa535f8b9218f42f94ae592962b929aec23b04e54d6e21f93598486228e451807ea6af15342fb5353993204ba86dc43d21b54d2e219807f0eda1d943a590b7269148fe91f8450a6934b340465007828a401a9a3c1e1036d269621989a525154d162b9869703914d0e0a88192a4970ddc925533d81b60ddc122889aa5d701149754a5385f604e45298758a6731a84351861ca65b11dc71341c5853e0712099c13300f94c7e31e85c923e94c262168882a33f01141dd92e10a9a467a983c63d08622162982c42d116d0de60a28098868b0de41a28814902f1d6c40b53038b3a3ec297cc1410dbe2472978c3e714d145468a880728aab1da43ff84648a9f0ecc0d080348a2309fc06944e38b9e138c3ea43d38d6e19ca17ad0a51f5d0a6614c82f480c718f402283a50e8e01fc94288b70aaa153c2f187650faa201c22d84e30a22213c1e983d110be018c2c151f1808a45d68f8928299e32084411917519e14bae2168848a5cb0bac16a52cd8016475a15cc43b057145f627083a522f94aee0a4841f02554ac635c85c28c57189c31585bca547160430f52938ff61efa948c2b7103d4a2635686a90a5545f689c917d0ff549d629d8454a4231b9c908526d820e053414f80d0907720ec3ca85fc9107016c441525d8a763c1292dc82d0f71220e01f888300e9496635c82d4910749041ea8ab101be220a7a1c5cd1e8518be26d862f1211491e35384d4a4734d14068522b85f60e3419e5225877621b42fb4951832a2542911c3a5100e1d0c3ea521f891a14cc2945219805e49e2909c5c9086e1f528f4c5c9086e1f62419c47508e220ca8f0c37d0e1d11fe039807501de078495840a388fe028a8e9c63d0b9215641108a8ca38f4a243df51c3891a4902881c5cb220546e611d8290a36b126c3395185885a4acc678c05b085a00fc410881f10461b0c403876125c60eec96d918500e9028e0518cf0a35b208440f88230d86201c3b087432095220e4288837110546ae0d0854a96230bec588519f88de4ac28ccc5d522c1464e8e79042a3131bec39d51878b9217d28c1c7030dad45e63ec84f90be9457e06a802f039d4546056873ca27f21542ae50a38ae620b2407c9a9101d214e85188571352214a89dc355039944ce270926a9007200c47d85f8a25f432c8eb51258a6a141a891c46f0262141a88fc00b0002484c109511d829604b2889c83910a1442e2e582212245101e270813d080d44162e588a4a207)) (q (ReplayFast.packedGroup 6 0x4ec78e485f80aa44a403a810d217d139e5b08b630e422d7222dc061087201141d2807f250a3504451876d0eca09043a590b7100e1f540458d69255a116c0728c5b0a32217c273886482db05b44444dcf8b0246e241bcd69255a477457e81d910ae20dc02f44e7909e1e94273815c9b970eec1dc854d08de4602620c24b1881144614285108297052c8564dc38d561a9c2e14d41808a4d6a688c27f0506071a659c15123b9310612682d4979b42947c44b7d95fa185c6b44ac78b3a38024d2c27f25c901de118807692a3201c3b24905a2ca3da2436c6411c29200e401908107ce39da401c3e507d639ba3e2c63d1d0509261b581d505be09243e283968f87136409746298dc2461a157c231055d17e66ca83e7184d10660a380a10831178e27d83b88bbb1904401455590da17c2145c55521c508560b28ac282f3343c68882d4822710f43ea40918dbe461a02cc05907c60244089828b02f237346e88e7707ce420432581f90ae505e602c83e302260a2c0488227008a0e9432581f902f238342e58c2b184e08542ee80990dc215cc733807f0eda1d9447d90b7100e1f549ab8061042a192c2df858107b2477424684d902a214648878e708bbb0e7c11882730476228a10ac439087a399c4d08e7082f30a2c113821501321b840bc85cb1a8217da2b9c58d239e110c890916f0b8612742b986b9105a17e20bcc28b042a0264370805907ce044c048856303f2192c11383e30bc215341db90c322de16fc2e2896d0b1e1ae435b876d0b9623ec3a585f50bba05e41338ab482f307e42b183e70132192c861916f07c616fc2c785c50d721adc3b6874b0bba01143b590d30bc60aa40e6801f1f4a04fc0bc83b508521bdc4cb850d0a1641ec39b871f09b211143148bcc8bc701340e68287207a3f84234907b028a265a2eecd95005e065410b82f705f63f845639352842b01641f3811303f20244325828b044e01141cf823104e608ec2e5807f0eda1d9447d874b216e475c10a819505ee17742a685f31b9617dc39586d916fa06241b145dd83f20e7c325823104e60934125823b218645bc0e582af1eaa36544db808905aa042421e815124de128c83d428b8122044c113805907c601141f283eb0516385461f8c431cde192c0fc934b0b1a110c890916f047618c424e90a28517016408983eb07ca024411380450c9607e4145916f0a9a2412145c6411c1601fc9a5876d047623ec87c86e11c9e06de1cf823104e5044e0db8091044e01642f08045076a0a2c2f181131cee0f9c4b690810eda1ea42ee411380b2089c04881b7051645dc3b688fb0b96044a2eec64b07c64d1c89086ad0886473c2c6916f0b861ae435b857f0cde17742fcc7b92335178e0db8091044e01641d28e4318820f9c4b690150eca268480f85cb21b50a2e32583e30a9a15647218d2d1a520f9c80a858d088644848b7927b0b7612740fa86b724b506de02c83eb07ca024411383e3008a0a2c03f876d0eca23ec3d490b7036e39bc72086410ab21b7c2fc41b78866192c2c689a1239e110c89080530d5a1274046823b0c620a442e385df0e1a0b2441686b70b76170c2a681e10be619040db8e4a851701641f583e50122089c1d28c411c164dbc2ac89a10c82383c2e585f311f6370a048c22705161f0c84b8e7512da1db447d86df238a011414587c300b2024473a82271ec6425c02a83e720fe25b43b290b70dbe373c31c876b21a61db43a581f9074a15341db85e3196602644a889a51c6a0ff42854e35a16e1f5404584d902a2136c286908f0a662b0a4a8c04d12a211a471a4951a0b23fbc9218951207938d686d908e996707e41cf823104e6279411d9165136e25be21e908e8f87011411387c30516383421f88918b924d623e1c22722d61f0c2e4828b044e01147b2863b23e91f0e113854d22d601641f3828b008a3d947aa863b0f86401c04c47c385163d9404881f900b20f8c11889e5112245946598f5e8517089c02c804507d60a2c7098e830f6f01fc2198641147e208456d428b80b20fac113804505161edc8f993608f6f1b7c70a4091844e38d404885cb2046156484b87c302271b7c2fb40919c6a089c02283a52162444c04885c91cee383431d896f1ca102462e48f35204a10fc31d82430be621a443990b70f6e206c3ea876f23ae085455c808300160bdc089901f026202447e0911b82a248d2889c2271c6a42c42ac8e42a163172402290b10ab21f0c2f9863b1eca06641219103a17625b2858d35b1e6938d61138059008a0fac71a8e490ab23a0c482c5cb00fe19044824e35844e011471a8059044e01141458c409c6b156498f4dcb8bee1cb42f94d41a16225b269ed0d30a15349e0b4852899671b7c2e483a50a6e136c17e920d10d20edc2f84c419e6a0fac7024c3da23644e22f8c5c90c7617c24d2c099027e3ec248ec6a90521226e26d8504911714ec7e84059844e0162105c20b1271212640f8823216e1d849264747853e4862327c349025911fe361881f10460eec85b876125b90e3e3af87732499018e3208e8280b3222c022874700fe153451f882100c6016479a8f3d260e190479d91f110b2115432583f722de2594397826d17750166031804503f201641c793350c96489a1c7c07f147e20840cdc64124e901660fc80630e8e153402c809926ce4baa02cc0631c1a) (q (ReplayFast.packedGroup 6 0x294c6d382fb001e002404d9101042e01cc3fe83770baa150c17281d503f5358662086309a8310c47b44a998a9a2a6242fc04500fe1da43ff83bb147e20843b28807216e4a149b28dcb25551d6e85b88071b950dc62e88d4081ff03fc14e885f0eb601641b8475b80b201149b59285074a25b43b2805503461da43b0927d0ffe0eec1728685033a1cf406c80a90eb61e4407c475b808a25b43b4876124fa1ffc1dd936b05ca4a14342819d133607a40ea90ba85ff11743c589d5013a221c0aa84e105fe45ea3a0c0db06ee25d207fc85f053a016407f83719ce610cc45b810d8a763a0207fc0a900b201141d2936b12da01543b28769250a42dc3cb87610ffe49f41dd81e105ca153407f8bf5021a3cdc0ea8741204236fc0d384710e7a036407c878b13aa02741b8837722011d0651f882125564b1c29d8de0821b4a14022896d0ed21ffc1dd868526d61d8493e82e50eca42dc02a8059074a18e43259365212640846df843f03c6069c2a989b701161cf412380db08ba0b043be875b109e045c2e787d481ff01144b687690ffe0eec2a6936b0ec249f417281e1250a28fc4108765216e03bc02a80a900b20e94098810d1e6e075407f839f11b240846df8dbb034e04ec23882410e7a03643a048d988664aac46c808a81ff01140a280ff1ac24b1c04c4f37936e2bf4219843f20fa45bc849410d808a4dac4b687690ec249f417287ff07761d9485b928500aa01641d286390c964d9484990211b7e36ec21f81e3034e26dc045873d048e036c22e810d0e81217e14e885e96bb2f3c3968bb890bf01647b080451e6e020c51f882116ba1da43ff87610eca201c7088f61008a0ee41dd854d10be24240f08f3b1eda45bc9848f589e7736d47b74f3780b23d84022807f147e208402c813b12123ca42348f669e3b1b8c286429d84460a7272cc21f2031372e5be88369a331dcc85b86c3103e0ee42f1c4ff2555169e2b79366872740fc03e91bb147e06b41c7429d8bc6169c0fc8099043601141c9829d0ade193415a8b6113ca486c36c8d191b9604c40a3807d1c5a1d943b584e1121a434c2848e530a664b7c8b28e4e9b97086c04c81071b961ffc41192ab1abb14ec4de4d1983f2086c04c829d0c9a10cc0228d191aba04c403e8765216e26dc11d8dd1830e09ca6aec21b013201146e58805228e10cc1d287fb0ffe42dc41189b71ba24aaa699c4f70fa93466077818d26ba4a6a14ec433043601340fc8d11034601640228d631ac239546ae838f147e1b0c03e83bb026215346e581cb21d603bc080819f25fa4a6c14e905704760e6c32582728727086c02c80451c0e3d1c15a86d91a3204c481f807d0ed628fc8698821037214ec1c94d1980b23d1c699846f020e48822d3c5e3013238d478e85a715cb087c71e45a78436169c21980a9008a015457283bb1cb21fec40290b70ec626dc045927d03aa0ddc06d82e501f21e2c4ea821f1a312b9610d85a708660114572813100fa46ec51f81ad1a320e3a572c64d0436153490d85a7043e015421980451a320e3c51f86c300fa48f41dc8fbb09fe2b948564f1d80b2087c8014e35843e3cba699c045074a0ee430a87ff0276208c78f890926e9178e2f1821b17fb0a7c0fc804d038e00bc0a68bfc9a57463421992ab011603bc46cc5332685178e2f188d898b716c430248d9808a0eec361821b207e05341cf8d3318b6169c46c813b043e390c6958fc1071e11a421e901e91b31ffc41187fb074a10cc95588d91ba313dc10187d491b31ffc41192ab0a6610cc3fd90b7011e054446c4c5b8d86016410f90210866316a699d03f008a0eec3ff8823043e219679a886508d2242479b4b5d8c72192c9738f6c939f05341cf89ce95cb4aac0a89208928f14ec3b590d31fa1178e2a6821b015201642f18b6115ca251c5ae4c5b9a6e34cc1c78e46928f086c2a68b6100b20e944a34ae5843615345728b618c9a452a572c05916c1178e1cf814d0a9a086c05480590bc62b945ae864d0c0a1b6410f89cf808a01f451f8821139e392c7218b638a764aaa4e7c04500fa1dac86987690ec21d9485b91bb231a02240f080ef02a209cc0c9823b0a66273c4db4b5d808a01f410f8d371a66391c963902095cb011403e8a3f10421dac869854d04362d8432686050db2087c4e4cf351e7a14ec0dc485f808a38447b08a6900ea24247ac805322ca3d9a2f1c5e310be087c1d2804500b2251c2a6864d0436181490d839f029a272423480a1215a04b40a881770692034423783b90ff620143ff90b70ec6208c0448e43194e4aaa044c055011201d411d81e104e527265ae8dd1043619342a6921b00b204ec7e08fc50a7645542eb918508223efc8b7825715c9251e10f8d371a66391c810843302760e3c7e18469204e2424930881f040642dc4db485f8436153402c8b610c9a181410f8f3b1c0a3cd479e88650bae14ec23480a1230a2a0479991d9128d081e02a80750ec644a442f8111040e20722f1c21b0a9a01645b18c5b0c9a181490d821f087e053402285e3014242b4096815102ee0d24068846f077227243fd45e3887e01142e885e31512374609d8e2a8bc70e942f1877298b7087c21f8045074a34dc6998e47071e17442f1c6c30bc61f625b1c21f074a3cd479e88650ba236d4234882124c23cda5b0c21f1e712d7609d8fc690cb) (ReplayFast.packedGroup 6 0xfdc3268bcf17722d7431f872117a23c645e9824d134247621c7c42d071e4aca1ffc53b1e350e3e21680451042207c4118a3f0d861d848a18cf107760ee491182ff8d0a11c47a1429d843e3c2a0cec223013103fe005819d01fe016402283a500fe4a143b287690ec21ffc1dd8685053a39cc7d782f5a6d6015493e82e505e90a7602c82ff008a01fc94287690ffe0eec34287610eca0e949b5805524fa0b9414e82f593f6454214ecce919da4b1a0cec00b01fe016417f82f500aa016402283a508660a7481f861500fa46ec5fa819d147e06b4676838e853b016414e839f214a0f5e0a28f9685ff4294712429d826210cc02283a500aa09dc1dd83b9053a10cc0228ce919da346427f92dd24024aaa0cec07d0ed21d843b2868500aa46ec8c69151035a03cc0ce429d816e02c48c687710ebe07fc00a427780aa1fec40287ff216e1d8c4118d2a81ff016400590a51e2d022609d890c80af0b14127400b81fe015c14e800b250a022423a846f18521934032804500fe1d943b490b7100e1ffc1dd854d04ee399c6b492ad23ba150407281511cee0bfc30282350132116c03b85d510650bfe083846f091a39dc614864d00ca1b6417f809900ee39c4419853d0d761d0c26842ff846a05341cf921b0326444429990551c6509de022807f0ed21ffc1dd854d020e19341fb88511ce239dc29b8077013208d40a6921b17022c740bf813b222238ca044c64d00ca02a4022936b12da03bc3b687650ed24a143a590b7100e1d843ff846f24fa0eec2a68089013209dc302823305fe0f5c27183ff087210f480a907b034e11a410b82fb1fc10bfe0f080ef10a245bc17f84e3087e25ba271c2e500aa26dc04581d50e810bfe5448dc684ef1b64022936b01de4a144b68765216e1da43b087ff0776153404480990d0a49f417288070f2e28fc02a864d00ca02a41d2827707ae138c21c84231ad22bf455680df0a8207640d380f905fe1cf2271c96d0eca201c1eb9285008a1da43ff83bb0d0a4dac3b0927d05ca1e5c85b806501520164840814500ee41ec2348fe101ba03e43c587910f2a43ec44088a109321acc2c8843f0c8a224c11984e32029224e5c18b97096e2e2a2c8c055136e022c0ea837713a90f5e3518d691b2d09de36c804526d603bc942896d0eca42dc3b487610ffe0eec2a680890132193493e81e1218611bc3b590d307ee21448b785c50b7e09a435b86b90b221bc41eb866d0d9a04c40a388930a6609da449d28508de01149b580ef099e129416a839b02e60e2c11d825517022e0c5bd873726ed1d0e34586f081131934022927d03c208d40a6839f04e6022411d8151136e2bf40c9843f087a14f483d916f211d002e07f805700ca0a740548059008a01fc219885f0ed21dac51f88b7250a1ffc869882108de0eec15f800b0e85221e0508883828e04b23a1c107194e21443a18e4e90a30fdc21047439cde05140dc4653912604a2005c04500fe1da43ff83bb0a9a4a142378433116e14cc51f88210eca42dc3b687a90c9a08d40a6839f0c0a1b6408380d111b2064c143800b02a2023c11d827303c206cc91084ff139d0afe942804500fe1da43b08765216e10cc45b9365074a4dac93e89f3136e0b9415f80f90f22220429d84f30c86184c3ea45cf87fa0ffc4f744e3835e40f2224c199258910d611a86050dd63ffa1ebd221247101de0228145200a2c2a02bc29d250a011403f87690ffe0eec34287610eca201c3cb80ff00ca02a41d2805700ee383465b8f5500b629a4238807305ca0f5c7af8435114a490496d854301be075c07c878b1352221c271885687af0b9402d80a90a1e11a479284e102764c9407c878b135243ec1eb885103ae194c42b407780ae01dc705842d116e0c0629d8e1480ef011403f8a3f1042242408387690ffe0eec3b08765100e4a14326806500ee0c047ab8cbf1b7d0c06022807f147e208448487690ffe0eec3b590d30ec21d94942806508d23c9c18081b91e5a0194942804500fe1d943b487610ffe0eec51f882112123c9c18088070ede0e942708449250610b454e88830c222072224c065196236ea0dcc53b0dc606e2180c8070f2e3d0465591ed1e3e2ac454e87432482488c44193250a82173c4194077808a01fc3b487ff077615343b0928508de08d40a6839f00ee486c30280d1069246f4022807f0ed21ffc1dd854d0c0a1b6451f882112121dac8698765100e1e5c94280651e4e2c6c5908b05139206e458c87370aa613cc2248f5d19963cb49208301264a20ca793d285027613fc9828f228ffb1e5407c4057820e011403f87690ffe0eec2a6876b21a64a14237864d07ee108402b8f5f0ffa02640a28de19eca2c2e37189968ffb08d40a6921b0c0a2c74068813b069246f47924057a50a11bc08383f70842011403f8a3f1042015c4848e0e80af4a14237810707ee1084022807f0ed21ffc1dd854d147e2084326806500ae1ff44848145197e36ec7938147233a2c74432c2630b891ff64848f44884314f42104057808a01fc3b487ff0776153451f88210ec24a1423787650c9a02a41d28315046a05341cf80770c0a2c2c58e80d116f621941a482e116e60da41c887f30f1e03e402b80d90ffa069c39e4dbfa50610b454e88830c22488a6ddc13b250a11c4022807f0ed21ffc1dd86850ec21d943cb876d0e96)))) (q (q (ReplayFast.packedGroup 6 0x11bc1868c8b1a9e086c326839f0c0a0d7464986d9026214ec2864bef846a45523c2c24319160c362eb823522610be617c830d188e01542198c5d009e313464182cb05920b0c1668bef1916090c0468773216e20fc3cc878502a21d4c2378143225616740b2914918f91e160288c55009e3134147803705960b2416182cd05020a143c2883d0ea611bc0a180c3012e167409784ed09b2449463e4bef861a320c3248c830bae19b43328beb8de23c32186c2f9009e014401b8275061a32945f88ccf1a2e10cc09f90a10eca28fc85b89b7048634ec5f583e915592fae02880170ff2348a186c04f006e0a04142821f00fe1da43c3830d1982326c654828f027e1d4c2378a13018632f404b8ca109da19be0b2812e861b0be42198037043e01fc3b290b70ed21d843b6874b009e005c13a830d17de394467987f919ba0fa493e84e326d50c3617c8037002e01fc3b687650e960c346af875308de39445098d671aae19342eb87f9088a352c1f49336861b00dc03f876d0f520a3c999819905f204fc2198055006e01fc3b290b7011605443b590d3061a377c58586e30a763f445cf430d806e0e542a681e1027e0a3c219805500fe1d9485b808b02a21da43c3801717d619b416482850c9a19bc3d783f508de171406180971a320c3420a925e8cdf19bc165859715c92fae33685d70c8e3c3489a875285f3013c0288037002e0eb413a8bf918622ffc6088beb180a305c2138229051e04fc03f876d0eca1ea43a587eb216e3d0c2eb864903320e540d9854d0c061b6481e833f256a302c17c82df218e30bc3fc8c2315fa47740ea8159234d3d0e5ff8e5118713cee21392169e6f05240934f2d8ea611bc509c53514253c9e0f08f1f8ada2b9278ac48501a93c36213856d0c053c2e859910a8e931d249214e598c82332271ac821248a207a6ddc3e500152e7e14082851a162e7c6e94d71903e4ba2678c23319e1346616582c905860b346508d1902f134ae11183709a332a246054cf787d6005c0268bf9139a30448e7821f06e230e2678c28304fe15ec0e74a1b850609fc50d4cef843e25b2676c3eb001533ae3b6874b1ca12ece2378752976319046494ba9939a306c1f48d70939b0fac4e64ba1843e088c68b48a9808222a25cfc4ed025d0c8e140827f06462e7c5d9831717512e7e140827f063a0cbc5cf4323850209fc5d08bb106462f025f4c0450446020c5f48765001e1e5c6d342ef819e0bbc06a4ce9846a07e42b782b506b20722672c0a1060e447266ac22f0c51332e40d883c997f00e49834cb7a266207a658c54d185132ae2d382231c9910ae2e4842a993b08b49834c518aea30a2215c63d085530a6027848507f20f12534c04d046207e414f8a68980f109c8ad47f58af6109c3fa4a6981aa00bc56b48af80720a7c026805b14d201cc0f080ef115e2b5a5e8c1f90aea4d9a2d3c1f90b4d2e2e27c9360970312a42984b7b8c762d7636f90f8948700e40398a4321c52c868d68938963b208c4464b198aea0fe42e24b05a2a61d4a572c3f90b7d2b1e30b87c69543025c7cc447d884e15b4326875308fa10d23a9c42707f21d4a4f9c21d05f61d024e7c2e703d127262708e2e92df028485748938272220602192a6906708841138ec28ee3261c0d789a28e83066460446cb845e08b47fd46678446087c7fd4395827e0a3c1ca80828cab33bc67582d48c9f190478346458096474a2f1c63f0c7a3c122cecc51189e0b522c8c21d1da513ee76383e51d890f5e0a083d689a31ab4268447f828a3dd2230c21f1a690c36097812902920c3222dc6ed06bd0ffe1138e588727199c55042bfa49e01fa090c29f009a0afa08ec11d0242003c202821686f3051409d8fce8677074487542f586aa034a163c1c921d6193a15fc3bb07721534237915e856713842854277885a48a207fc2231c69002e13b800b05664df415f82b3008a09dc03f87690ffe0eec3b08765216e4a1407f8065001601641d2936b24fa0b1c672839309c50afe159827700164baa159c27701fe0194005805905661674022807f147e208415f92aa856709dc07f80650016016415942c78d0a01fc3b4876105ea1d9215fc2bf05790ace022807f147e2084563859d1e363274484853b1b6a3c541c783ff1e310a761118ae484ef429413b4057858e015a13bc29d01fe002c03282771c4233941c982b306760de21c9c439087e10f48f18fa513423eb219dcce50436193403282b3026204ec7bd833b03f21912159c045072509de13b845b0866019402282b3255611fc111846088ff0114850903f0ed64b1c8698cd5037233da230c1310a7613fc651859085670114410847f147e33540a2807c84ef10cc02c82770566208495582bd8a7638a2159cc0700ca01141d28a3f0d8601f41dd83b909f61a1423887d90a86087c8cc4277873e10cc10d864d00ca016402286cb026209dc1dd83b90d0a178c022882308fe1d8432a82b3057a087c230927c8d9710cc8dd90a103c21d9413990b70d9519162b782b50c2b0724875921b0c9d164613b83b888ff011423f882088b7088c70d429d801638047898223053a3c321ffc9a11e210a7600580ff193a086c032805907fe0e3c788845b03f20a7222dc64d073e0ffc139859108b63c6a2c8c045074a14f478a890910421b0c93083bb0a9a45bc2e88f1888b7) (ReplayFast.packedGroup 6 0x2fde6e583ba97e301141d284e117e12f963b9880910422f925f8c7d50eca161a5f2cb7d25152f2e3d0881c965b005c1e04b2982764282593c039010526b6040876d0ed623ec86989ad0bed196e149865b03d52c5e16d80b9052d1eb635185410f590c9658b8325165a2c9c18c8b28965b0cac18f8b2c97872f0c5e58bbf0e422f925e5c71f0e6e2f2a5e1c7330e621c645e14bef809a0a7c0e74ba99d3e04dc7584ba18bb2152a5bcc4c124bd286e897877293df19044de47c18dbe24f21a9c05506a51e863d087c113dd283e60c8a9c928f0c8c1038059128e244460d8039141e1dcc51f807f214208bc09882491a89283e488820700b22ea460d84330cda0b244db823b15123614325858d13421c341484947840e01644888cac86470c8c1038059050a251c2198a1b2516208450788cf11b219bc67c4a0fa51620842198207050a283c46c866f19f5286e10386411a7e24446c64a0f840e172c4934947840e33246528641119e32a43708145040e43e4439876f21422ffa467c2070bc219b4332828104fe0e7c118845a822310cc33787730b96089c5528081000a0004003808b021e04444679242922301440fc8a1a91b328fc2198227154a02040038131215d19be51f8aa5000e482a191c207064618e4320866f040e08b40d185e10cda199446c839f194608e4377818716f123661038043045a01fc3b6874b147e20842198765216e442c11d85e1034630fc9b580550116036c0a887690ec249f40f080ef00b209d446c8273047226240a68d8d17ee344c67a8ff724060fe4514466f840e3964191c043040e08b402c9365195a2ffc65f91b310b245d4662876d147e32bc47d882107ea1fe496c8911002e445217cc09703321d143cd8da6840f081c17c83230cde319413f8c1b175200e43aa8d1d043e01fc3b290b7174236145448cac8cdf0c8c1038c6506460be4103828104fe283c10d82231a8a0e7c3378c1b06be04c40a480390db2363403e894719f9283e10382f906461e7c5074ba18bae19345ed8cad04762e7e21989b6941f3474656804300fe28fc41092ab140f14ec6c6432385f2081c1918a070016283c1f58c170646011413f814500fa1db43a5864d0eaa2ea46088f4322de095c5874a0f86460114337813100fa1dac8698149046a0a0413f839f06be1b64676888b9816222c61f4a0785f20c8c2a68a07026240fc1f58a0f029a23cc6024a0f86461534098903f07d615bc14e8131207e0fac60b804500fa1da43ff83bd08de30440cc8395180a041c2888cf717fd281e2a682f9064601143378a0f043608cc03f8a070ed20fac3ff8c17077a11bc13f8c1103320e549608c04941f0be4337854d064619b4332856f140e0fac60b829d0de22de2503c2f9064601141dd88050ede2e8403f466f850209fc50343238cde0c8a503c39f046a0d724fbc3eb17f119be3cf854d18aa012c5fc8c4707d60eec3ff8823141d0c8e19189f68c0313b414082850cdd0c8e326879f18aa08d410d825504ce2fe4623843300aa0c8c8648c8a8647175c62e866d0cca0c8c37886028647175c33682c908121804319870d0a7a0c3419149f793ee19343028bf9188e0fac2198055140e09cc11d808d216e207c507c30d2555281e3368665073e1bc24fbc9f703c21e7c140828518aa322c02585d70c92486c8a58c4708662fe41f5805524fa44a43ae8151216e4cdc0978c6d13422dc24fbcbf903c200fc1f589f70c7e324a4fbd317188d1e7e13f8755846607e42b781c88b870fdc2c685c28cab0a0c13f804d03990c3629d8c9285f330c4641820719da35fa124c28104fe0e7c118835c840f0c3417c8d0b0492320c09d8c3121421d944868dd3216e081c54489a11bb10be6103830d049210cc17c83ad05960b241618283059a0a0413f828500f600d40298755024e05440bb808b019a320c3b9879f0ca91d5618682f900f630c41d68283050a00d4029810b049210cc16582c905860b341408131028e320c32a90a10eca42dc0458151025e2e7c1f9840d13ee284a230c7652621081e124830d1b420e9c21982f9075a0b2c1668c3100d6320c1f480390eaa248410d807b08c2342c68881e1040e46ea4c4c281050a3cda186c42705f20c324aac0971b4d1e16213878491ef0fe489b4755807210b41f4807f147e2084227853b1bbd0c362b6915884930be4660824919e23292124cc47075a0a0c1428043043e01fc3b590d3061a32a41248bef00690926021821f00fe1db43a5828100f6328417d813914a6262447b874104c6099c0c48955140e283c3aa824897df109c16582cd00d61e162b6915c861b0a0413f878485f30a0413f803700a20be41868c471982329410f807f0ed6434c3c2c235073e0d7c1ae86d9029233244458ca0861b0be418687851862015416582cd05920b0c027865500a234d42198037002e087c0cc807f0eca28fc85d90b7100e2084121808b1bb205443fc8da1074e0fa4956873d089e145404b8b9e8f0b013c028866d05920a0413f84270f0a090c2b6864d046a0e7c5b0921b22aa0d743858c1519e605cc0a481891a1e14b435a8dd48f0b109c3c2856d17dd1e16028803708660a0413f8235073e44c41ae85c70262228c03e821f182a1d948b18c10861b10cc17c8051050209fc6418bf918aa01543c2808d0ee620fc865856d0ea6)) (q (ReplayFast.packedGroup 6 0x81c68e805917f2311c2abc0551aad09d666282070b9218e413a89111a7e30443358c5484eb331413a842b840e32a43b6874b11f6353c0488cc884eb18e46628275040e17242188bf9188e01541fa8c931aa61dcc410887701164ba40a885330a7225a463e4275840e09d45fc8c4717da31b4215803d2532223450783a7262a0fa42ab85511042075c0f281a723f234ec3ef91e9002a091c06c93610d7a118c0fd4d1d98ca251c68e4cc58c9630e43258dc50c72322c4b68a3f1042331421984530a7637924f0c5c713c1428e1f593169a2309bc688505980a6248269ad0b325391f061d384391a6919ae01c87c08a4b14941c480e90e1a19ac25344678ff2005c1fa9121081e177c1e083c308ce15c282bc3eb007e015421985eb08a247e469d9317103e075417290b716b2022c3d5905586ee036c4ea4f9780aa10cc03f8f971f99414e86581992096046e00a811b248541461f58d3a8e7f011439f83bca0870ec41d6848a967b408c10f8ef889fb2cf45a084fd16951b4636890cca0833acc09b8ea0860701041814d3b886634ea815c13b026e3ab2814c40b083a182a1e3c427078d3e2e8159029201a3e2c97b901e8607050490a912d018900d61b983028057242c0158034a073109c8704b518e4e1c545a85037813239341f49032834306843394e9b8812103429645498a920fdc2cb4a538446294a5a9c71b16a52ea60cf81ca88ff2ea40a0847e97533a6c5d44ce5887e172467250058d4e1aac2e0500382823e42800c1f50b8927be1eb89ef01313ffe2b785c49f9f1b7c1eb4fc78dc628c41eb4fbb844a3b4274dcfbb028604f474d4fbb827e11fa429c5030a0229fa30bc61710a52cfe373814308ee2cfa7cbc7690ec21d9485b920494fb04ec53e4f95808624f27bacadf01a53da636f89968267055c0994f4788ee49427a2d0b70faa022c26c92689e871fec89c4cf58c224b6a41dc42d007e0f9c02d827719ea208440f88230d86201c3b083b9248201d423880df05ca20ec24a4f378f7247626b3c0610872359a76cc4330ff61ffc85b880710463b5e8ee92ad0a2a113a384d0b70ec2138c4a746cf8d9e1c223d3c7a70be93b561d282b69d6311dc9334e598a6e499a693c27b04fa1d320ddc03d00e106d60dd8005036926362e581990bee263410b458b89421104083853d01460fdc8b2885126421354243858b0d7219cc8cd84eb1a4d29f621680450b0e1d6e569903f14fa28fc3ad8e589d3f477490382769cb3208413b4e558bae11144384d71a4d635c2729cf95216a4aa26efc1411151085629e84ed0429375602d8cf49b7b4b7c6b1c41f266d357e2c58ba08eb71d6c3b24d3580c2480a5c6c40d171914c62518530971b0eb48ef8edc9713103c69a42f9808e0be25b2c58702764b225acc1d521f90b4e334866b094e0b4c2cb4b578e3a1c845b24b5596aa2e245ab851b17292d565c68b550a262d625c6c5150a2e2e3206bc3a701ad2c5e3448b16856b08cc15a4cf1840e36f2556c439155906a602381a8834b011c0d24b63888a44222a3c42723f50f5e1eb80988a0f025c09b927287af3b6472a854710be0f5c7e7837916521d944868f4687af39542a3885f16c60f246ea903907ae428451f882125fe141c8c98cf08a0f39542a3885f1baa40e41eb90a1147e208497f853509b61dac869850708de2d8c1f98d5f085e005c1e08f47136e08ec4a58cf199e2415a6afce551baa40e43b98a3f07ae42822a3ced916c6375481c85471f2e19de1f98107090a10822a3c67716c6375481c8d631abe48543b290b707e614f443a932100a63d1c219808b02a22b0c20684eb0782151c1e1467796c6375433b903896c73b646ef90431caa10b41f490a1147e20845b14ddf9baa40e41bc83d787ae37660278107090a15f26eace5507d6002c76c4dd3874a4a444844da180aa090c94e4837a16e201c41b4d858866015490492b29acf18cc316823b0b02437a6acc40d0a5135561d3921296bb19045ae438b8e0e0e6c1c54d0b88d23f224d6c53b0dbe04ec4d64cf18c7e26f25b1cd5d089d217e7a28cf120a2394c04c8ed700722d8c10d823304c60954135807f20021db43b2874b100e353c82985d717b641041f48a9d10be160478f903696c7026476b8e53007233c48288055086635546ac8d0b16c6208440f8823147e42dc3b089b70116253c039837703aa036c17287810f46161c0ae4b63937a394c67890511a162d8c04c48d786ee0b940ea80f111ad356e3d1815c99e333c476b4d5787d6352e12191f89a771144900918c99e3089c04c89ef0132394c01c807f147e20843b290b70eda23ec446904100b240dc04c8e531ab6355c7a2843300aa023411d8d3b20a633c49b04d3b8ff2192c4a5801717b634d62ef8edc9a47208427a92e89a3317445f84d0f807e1d843ff914124f9342e04c8d5b1aae0fac58290368f4f23ec3d34cf78ff2005c3c24cf5885a0fa49074cf387ce4cda678c6df1379095e455858d17b6019c12b92b118813396113935899831b7c65fc6e7137932f6376836091c323841b14caf8282435c8714cad828a2202654c04300fd329689d81ca9907189c8b34c3f8d2642a42bf4c3182ae44ac85a91dc983301d43a7c4e32319198e2788ce48a87150c8b0413380821d3c3318132982f00ec8a84c1588de3b522a3c5472279) (q (ReplayFast.packedGroup 6 0x363432092f8888f0dc433686650dd910ae1fd839f06e219b4332828104fe053465e43fb816605e46bb83711afe306c6a286e718ca00e4117814507da02046bd876b0c02434c67e8a071fa10dc605981790bc2081c6bb42c987ce002a124c5d1086e20720bcc179040e09246788c75196a09fc3aa8d290332002c10f916d07ce25b485d8dc523163652124c179040e309a0bcc24902f10b0e02a8f48849301642158c550b962fe401f83eb0492116c0fc8c5d0bc202cc33686650ce21bd437392250a9a1954626848b22720fec59f8801189e434c0b9889084930e9416582c905860b34140827f046209241cf8131029a05241af8c4d0b3a1b641b8442b80b2172c5fc83eb007e15641108bb115190fee09a83a50dce0dc61fd8c3c8647087c1b8428384860696021821f114505e60598d7700b231d2059c30d075a09d416582cd02f201ec30081a5184e32d46db803900aa244426d8d29050633c4213821f22da06644b68dc50eda1d943b590bb19ee485c2eb87eb21a601ac6ca82351e1a24841d388a501321b64027873d041e05142858ce301660cfa141cd290c0236dc01c866d0cca0a0413f82850bc20a0c03f8765216e0d4c0a881271312051c04c86f519c61b9c21541a58c020c344a383230d7a0694103807d0eda23ec140827f050a111c09684d909fa0e7c1b086d925aa112c87c44fd840e178413a866d0cca1bd46608b4b08964b52223c2070bc21804336866504fe051c0a485550dea33041f68d2f10be339c215c28f04722dba1f6c4db0a6a4b520d2c20700f60eb41408285026204b40938151034a2ffc6088433236605043b28c05216e013c82c808a834b10341f481a5028233841038c9b199e339c8d990b906a506966b68141009e33720bcc30d034a05e409d813104fe0a140a08ccd009e3c520bcc3ed073e0c344a386bd040e01f43b6874b0eca0a0413f81790db20d840a6842b17fe302c6088c05121a39443e08c2f18722684611442b840e1b7c186832307d236bc1868323050209fc1cf86d906be086c10386df147e20843b290b70eda23ec1f1827509fa111c22584f5085622ac6648017136e08ec5ed894b13c110ae3b2820704ea0b2c16485cb049e1f544e8842b1bc913f61868323216e0f8c10392e91a2633242708433136e4b4411d846f1bca22ac4a58b2c82f30c344a386bd040e01f43b590d30eca206485b876d11f60c8c1f1827505960b2416182cd09fa0fa44398cff19f232841168433136e4d8411d8179224216344d0848d0522342437c8d4890e70c347e8844b061a43e410344fd8d7a01f43b590d311150fb618689470d7a0c8c27e83ed181513f61868207128e155433686650bc21bd403e8765216e1db447d832305960b2416182cd07d20fb467f8ca119f610cc37389b726c208ec0bc894b047235940a78b2287db13843368665040e178437a807d0ed6434c13a828104fe330496a850b0a66112c6ae846f09fa2eb45da8317030e2f1a0d2c30d04ea19b43328c27196a340c01c85870eca42dc0d284271512371490b85d7046a2faa0d2c30d0072161c3b687eb02762444336866519e20a0c0d280990dea1b9c9158cf101320a0c140827f04722dfa0d2c30d0072161c3b590d302761384140827f050a0e7c0d28ce3009e05341b080d5051b1b644c241a5861a24446788283027600e42c38765121a36dc3b590d30ed21e1c3b0879709c234a402a8bf3076a025c6f1912b02a60694077828d0a1611bc42887c11b290a3636f8dcc834b00e405e81bb14860a340f181a525ea0e9c40883ec8d7b00e40218c108783066410f9102861b31d45fc8c4700aa0f04439877310422dc418686bd18da081c97489a1191521ce18682c305920b341658c47078216742708873254a10cc35e8c6d040e09d429e89a1191618f42e48abb0fb121ce02a8433040e022c85b881f1762114a1e0c0550866081c3008c7d0a6a21cc41f90cb1122054404590b7103e242497483c1191522463008c7d09b614d41038281050a2624093921118b90f063008c7d09b614d435e8c6d040e09d4140828507c622ac488801718aa442c11d8bdb1296107c1e09123025921ce3008c7d0a6a015421986bd18da081c13a8281050a1dcc410808d01164ba411d8151191604bc20f8bda8d7b081c1d3842d17f20fa435e8c4f0c0218bc63e46bd8d7a311c5fc805b009e31340288c55006e10b41d38207012e1eee110819921ea414c3a287730f76022c08c92428d7b0f2416582cd00d6311c030891118aa10b41d38207075a0b2c16482c3059a248403d859d04422fe435e803d07d2114482988208d7b2ec4103445b844e224213ac64d04e90a0e694822d18e909d6678828304ea086c22d85558aaa08b41178d168aab31541158c5c88b70e7c22d428384ea086c141827f0c96193448881f919e2071c0e480370a9a15545fc80591835155635e88cf10e6322c6328c9318ba0fac1dd86e10aa921ce02c88729123089462e4873844e319235ec22718e9116e3368665050209fc22d442b8486332213ac275198a32d46138c75085645b4694466b914e25b2215ccc504ea32d463a8c27007210ac1b88d7700a23442215c43f0466224467842758c7209d41038cc50cd610ac9af887311f61dbc4138ca925ce27dc632442b84ea331410386390cd615642158c648cd7) (ReplayFast.packedGroup 6 0xfa44594bf997f22bcc5778729148d0cf66118ac1158a1c9455e43118c9a107420583970622180c19e854d0452010c1d681450dc6020c51089170ed6434c4cb8c2f0a76311e0c48ac4985f08a4021906703320bec1ca8fd708d23e72611cc2315e61cc457d4c238e561c9c5774c1194c229cc3958a6a885714cc459433d828a0cf43f5876d11010cf61cb864d122a302c17b822926190c461148043075a104c205841d17de020c3b687eb0e961b643268d6b083600c419e82f70d9a245440a8311067e10ac1bf8381028e0a3c8f38fa0867b08a402183ad17de020c3b590d30eda1fac36c839718220cf447c82fb1fae265c29d8fd90a7a241a19ec6d9072e0eb400f8031029e308c6178c39067a0bec7eb8b9108de041c0694c39872e0c5c4c58a190e421ccc512933b143930be36c8397130e0d044fc8c278e421ccc502933b13f9308e36c8397050e167461691b10682306e3638c0515ee1c745774c11883600c41c08173025d30364da89a70e3226aa602cc050e421ccc57f4c0b98161c843968b0298172bdc38b8af2980b295c38c8a4a97ff01bc4714bf997f229443928a4a97f31ccc3968afa97e71ccc5604bef88360eb40188131028a0e0409d8fc897db17944524b7d8d3a122a1a5c41b0695221685b880716f921ce34b81cc8fcf140c5174767a37e28ba3abc75713220c7c4f3475786320c5c4c3439797da1d9c20e840b075e3bec77988031bfe3a640308873007e0eec2a683970eae3c146b5864d0c0e472c76747578c7a352a1cbcbed0ece3bec1d78ef31bfe3a64401803f10e60eec2a68c91192a1074019801f08263c1c32593370eba2ac493e82e503c20e5c78287bf1d9e072c12a86310b022a74406877b15fa47740ea90550f5607a21cbc76717da37fc01f83af10063a642058efb1de621cc1dd8f070c96104c20e93370eba49f455882e5103e09dc44687e71ace15349718c9706be17846b5915513a2180c3218ecf137a245436c8981110a06bc27f92b50d2e1d5c4f18369072d2fb63b383af1006002a007c00f03652fae29a8e9e8eb70f9421c875b24752f1e2b789f68ecf0ebc1d6906520da10742098ee91cca3d4c01c83e90ece404c5e39077193a08b465490790eca192c99b4bc7875a36441d790651b1a1074209864d13a226f46568765147e4cdc5f290788ecf0eb420e840b0ece35ac83b476783460eb483683af20ca39941f48ee900723d4c6c78d8b0ece2ab24e8c41d081608d44e84873875e3bcc20d84131db221cc7804789826a1e225cdd0d50a151e260248788865323fc504832914a12e5e75b81371d490d2e0188129069604ba5cac14902ca48d25c8c53b1e391c1638291e6850b0a140538566971f05848764a4989b6275a421c4db0a6e210a503cfb30a6e3eb20bac14102e9276e0a092d493af14dc96a48319062275c5ca87191721275e38f8731173520c65cb8b990e362e3a3c6ca07084e0f0a17ac0d305ea46c215dc6c714910a5e3f88a1683d7276c39489d681eb0b6c34381af052e07ac3e882bb117203d2341c0db06da275223dc2e51add03ee22c80fb0f1a11ea19cc2db016a1a0c19c88308c2f076430b4bb59f0614ec7bd42bd857a114a5d8c6a5058220e424c4bad9f06050475f4b7f8a6e14d47f84b7185b603f25b5c78f01f122fe05d80b7117d23ae47588f5035e242a32dc687035e196a5a5c04b247d2cfe31681dd0c652cb6213857b0c0d2c8e1b581d505be469a574c5d70c8e18b256dc4d7099e1adc8da46ad8d5a491a54ad04d25fd27867198a95028a38b40a08e170262380c56d8e3b0a762ba47158043043e0afa0d0c6e90dd618d42bd848103422782574c29f020e15bc93c802f13c12b6e54a81451c5a050470b85a71c562ba456d853b1c752ba62d3821f1c552b6e31c8e0308663034605804300fe22cc51f83e3104238ec31f8e39046a175c8988e2f04ee095c7184a959c6e2a543208e3a952b051471681411c2e38dc02c8e2f17a238ac1138e3b0dbe2a5215fc433057d2a562e58f94951b2f745ef872917790e0e1c18312950b3f741f38fe694c71ab435583da948701641eb4a178176194217ac2f5019d281e2b28e5493a32744304432f865e27e24fbc9d1046e40a24f0c23717dd274637486eb1249262626d86df22e5206e40d8a94930b1a5c1544789812e138423b91390ff620043cb878921a649523f1c21f16d5186e0ec861b10ad1f2e1b987cb02ba1e943f148d390021ffc869882311a614124b4c83f0fb2455c2844825a1a62094484494b848608848e44947888a1fec6b188729223172421982270486228c00280011a6a475a28fc51f04761be431948d981422362467c3eb1212201c6df48a7903e2422448c6bf0069222e2ba83f90a5d21ce1f287fb0ffe4b7c411853304ed1d0601f8ae924f91656034859507bd1bd62e58225142d1af637486728677029419d467185c619ec6eb8a63059d19b61788691156a46c2332c459017211ea32ac4eb0a4d16761ac8af881eb01bc07a45558d224cc2075c69105e20aaa073c0eb01cd03ee06f80fa89fb037c22c80b9092e2a1407d41eb8d0e06bc95c81ea88b71b3c1348608888f10c431f8ada885708743a043fb803604a21b8c43308623a5a1afc0b302f235dc1b88d7f18360a0413f83fb073e319401c842b19b2111c1af821b0b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc1d687c881ef0e5c1d983ad076203dc0e185b10d1a28044bd85a90b5e302c57988c70e6e2884562831709962ffc1188e4c81ef068c019801f15b203dc50081cd0d0e03ec56284bd1526132c4718b170fa220bc2598665155503ee1cb87370b6a2bca07bc1a3072e0d540df855511ca25ec05480cb11c60b7c549868501f62b1439b8af30b66167c5ff8ae701ee27a491b40fb91c6131c2598bff01f62aaa2f5c2a70066007c2f5883303f2072a419c1a3072e0ecc1d885b10b361a342d4897b15ce302c57982df03ae1a8c463873703d2288456287ab04f20da426584b313aa238c06f8aaa8f931a342bf45eb854e26bc0c08c9a854f21140c08397075a00cc00f86f70d161bb4366835906b623a456581cf0bd60a9c63689a2854f0d641ad8033003e1a2c56581cf075a0a9c6368986854f1c841ac835b0066007c3458acb039e0c5416b86871066326c4d3898b0b6a25343b882930b961f242fa82a710de34e4869926299370eb46364833875a100480781b1134d17ae42281810dee0d641ad8033003e1a2c56581cf0dda1b1c1d689b5140a20cc56e85eb19352b2e1d983ad0afe16c486e48338d16060437686c7108a1bdc1ad89b500660eb400f883291d31a2c0c086ed00661bdc1ad86c7072e0eb400f87370e4626d4419caf7080216d43068832908b09b40c0839711fe23a448988450e5e1c8c48b891b12331a2c53c484584da23fc0c08397075a21146508916908b211447a88e91226241c2658031003e12f406785550d2203ac13688ff03020e5c0198a7906ae246c390890f03f21832422c90711d2244c13688ff03020e5c20e840b075a007c1d8841300620a1c56588b5019a32f448b86f70d16122c3768a791206270c366891b01720d743908f9f1eee086c2708509108a172c48c4cbd84da23fc0c08397075a3286396890f189f1b7c2004acb91d2132c48948e984da23fc0c083970e521cd438e8917120e246c37b8a79217a0c5434a869711d2240c47a8671116a063c483426d8322061c627839f04e206041cb841b075a05f48888acb04da243c50c893f021e3f6c7e486e10dee2bca336c71b15dd09b620e839f189e106c0be9111003e00c40c680cd20922b2c13f827103020e5c1d68033082632f4354892504da1b1c133825b067a3284336859b0c6132f613f839f0302107420d8cbd0d4e249437b86d6997b06041cb83ad19420e7c1388181197a0e5a627c39f03021bdc6274cbd8826107431983ad04a631944184c4f872e09c419e839f0aaa05f40c68c4f0062106c0be8129197a0e5a664cac5198b13fc5494cc18d1e410a65ec3ad18ba245c3958906996b12f40674ca9875a3172439c033003e1a4c4394c6d906631b2650cca10c8218ec8354ca1a0d218fc83a4c9b8362403a649c13b13c1322e29188ec98fb007c01880cd097e0352636cee5043e403a632d31d044e3eea62ec1752081315662a8c5d15921c445624c5d8e361c9c5814c5595f62bfc38a8ac0989f2bcc4fc88db121e24fc06d833895db1a54245462587660ebc3128aec989b043c7e447718ee206ac0d689f4987329441cb8bf9148e166c3958a41185f28e41e684b3146530b60c8833c984728ac61185af17f1309e6118bf90b5e29aa611c5ab0b5209425ffcbff14e530466068b030e462b12606c72f0e2e2b225f7c72f0e6a2bea2ffc5ff15f61cd45624ae395fe1c5c57d49bb872e17fc394871716d22bfa2ffc7290e5e2b02197c8df0e52231218fc97b0e2e25fa18cc6a90d8e2492188c0b91f0d07ae0f589ba852b0a544bd426184c22b9a14ac9590e5225da130cae30e522902128ca2b14de1ca45394181872e10742058d6b0c9a0604128835f13a1094611a83ad0d4e1aa46908251181909566028af715de1c745234251875a087c63441818c9a0e5c20e841b075a104c12886a70d5235e493f8d890c7e2bdc57786fb0e361c746be8abd148e06044af4251875a0c4477083110c9a10742058d6b072e0eb418c8ed104a2180c12a826715e62fe452391b1065d09561d6841d082618fc773826717f2166c12a863084a30eb4188839706323b4420e840b1ad63b0c1af864d0bfe14ec130863f1dce099c1d68ed11d86086c20e841317de0c7c1478ea1182218cc14a8251187225640d78a3c9823007c01886c7122a44d461c80d301aa061451c4bef872e2be48d8842b8d8e301218fc397184e279a130c21b072e2b441308a47063e2bbc38e8af70d8e245457c8c3913f10c7e8d8868b13f224943668c3884c309846168973035e27e218cc35f0c9a10742058d6b0762181c304856b0d9a10ac5f789a714320c6418f8a47185a27e25f7c41d0816193430483b10c0e15ac36384130c7e2fbc3198ae90b36096c6024bef875a3b9a215c3ad1da10c461d6835f0c9a10742058d6b072e0ec42098311013210ac30386090ad6313436389a7185e18fc2cd862d207510ae04c83ad075e40cc216841d081635ac7fd8043083600c410d819908561b645f780830a761db43b5874b21a614247e884051f92085c17b8f3f025e01840a8919688570eb410d8099075e40cc216841d081635ac7fd80430c9a40dc071842b18210c461d6841d081635ac1cb8311201610742058d6b075a0ebc804842d0a76313471f8039184531361d68666985f107420583b10c0e3034363856a9847) (ReplayFast.packedGroup 6 0x132c2598bff21fe2aaa102c181075a0e5c0b883111816100420e841b01ee1a9c13f8691124a1b5c0368335181a28c41838204862303dc353827f0d2224940b8806d026209b40c08397083a102c1d6841314ae294438a87131472291c102840113861b84518417181ee01b4098826d08360ecc1d88031062205c452883610d22231c09682050a0228e21e7c70101a90d86136831102e2294407b806d026206041cb83b3075a0ec47e38361118e1a3c3f3431181ee060448c417181ee01b40c08397075a0c4426281710e5a0f3c200842b8a062a2a0b8c06d0262007c0b8803101ee0c4426280d5152613fc562834719510c46188806d026205c400f8031019a06041cb83ad0e5a0f3c2008f9f13f202d446d43cf8dbe0e5a188c06d026205c400f8031019a09b41d688e3140202d41968f9106c223b451d8ca882e303dc036813103020e5c20d83b3075a007c1d88031075e1a44463812d040a0d342da859f0b660f3c62e80cf095a0c444718aab14e625ec0b88ae6879f01b407b8181072e131425c831119910f2e27f8ac4869b0d34579873715890d36396872f15790c463978311153629841e68ab6840b03dc0368131003e00c426584bd019e32a20e1c205145903de136834d072e03dc0e18a5086ab12fc462434d80da04c41cb80f70bfe0a4c1a38a5b06aa03dc036813104da0d841a6435580da04c41cb80f70bfe0a4c1a3826d19520c3c1a685eb06c50d360368131072e03dc2ff8293068e05fc1d6834d0e5228741aa8940869b0eb4510835512890c3e1d983b1061e0a8c4634347883600c40968c8b02510a4e57187290e3a2c0a07bc29301ee0d1c018806d0262106c0c082a7025a32a21a3c18104da0e5c1d686f706ae0a7c16e8c6d0e3a264216ec27f0d2e0c641d68357053e31b44da40f785ba01b4098801f0062035434a826d03020e5c3768c7d0d8e081407b8a3885bb01b41368181075a0ec41a389e705ba19f437b83151a9a225c5118a1715da28ba1a3c397075a0ec438e8aed00da060437b834d068e01b4098841b006232a40968a3b11d90d3603683ad18ba06041d68f9f0dee01b4098841b006204b4182834d1d4228ec11391d913690d5618d8c4c868f2a5c05d8a04854f1a5c36683490ddd0a4e1cb806d04da292c149813103020eb41d886f7068e1a542458c7d06ae0a7c153434783020e5c036826d14960a4c098841b075a007c018834715de301453c90bd0d2e04a406a8c5c868f060437b839700da09b452582930262107420583ad08260d5436689c3068e0d5c4d58c5d14d231b21a3ca8f0262007c01889fd01aa02ec1a34355951e060437b839700da09b4525829302620eb4019801f00621bb40c1869715aa27f406a80bb068e0d340e789ab03623e1a1a3c3ad0262106c018812d143a3ddc087817f12810a4e1028ac10d521b1c1498275124a1a5427f8a8e837f06fc39b872115910a9e63689aa85430a4c5f98abc85271cdc39a8aee840b0814564871d1581081639a872315fd06fe57b8723157903ee559873515a903de38d8a5680db21141368181072e00cc00f80f700da294437b835906b603ec0e381cf0d2616b42d886ed0856291a07dc26d00da29440c086f706b6326c4c8406d875a0e5c0c0806d0bde0c447e3826d052603ec51e820512b206bc0d681be840b16d42d285b9148e2904515872b185d06fe4c8835513cd01b61cb8181075a1b6413681bf072e06041d6806d1f8e0616019801f0b5216d4652406d872e060418883ad1f8e1b6413683a30762291c3958a39096628cc0c2835505420d1c14f84cb1322122c50484c7118a17b45178a2b1cc23e7c1e783cb00da13e40568204830b09b41cb8033003e06146118a2b0b7207320c2c033003e30e41e681cd0b4a290207bc84503020e5c1d680f71f8e06141aa860d04620a9a306c185072e1b6413685eb84d62fe2153c3ad072e06042f783110e5e1cb407d82a7157a2b444fc84b3154606bc2f589728bdf1b7c80745eb898e169453583cd15c10c461d683af0dbe418217ac3cd09662a7a0c2c3970e5a06040c2829305ea16d464d89a685eb060407d83ad054e25cc4d38ad10bde06b480742a783020e5c1d68c4e85270e5c36c826d038706041d681be830b0eb41cb81811f8e1cbc39686d904da00cc00f81f9194a309c0c281bf989e2fe20c2c033003e0eb41d7860d0b3625cc55e8ae1099612cc46d8aa302e301bc87f40f7908a09b40c083970066007c07b81710dee0d641ad81bf030a073c34985ad18361bb20c2c1810dee0d6c1ac8315072e0eb463689ab130e1cd438e899f136a42f453c89230d2a26643388185117506fe0b8884503021bdc1ad803306b20c5407b8397075a007c0e38c3f037e00cc00f81c7193506fe4d58987129a0b8c38e87330cfa1dc44da89a705262bd43e7898313364d3a0b8c0f7108a05c41cb41ab87660eb40d581ad14022b6434d857e82e32fbc62340f7908a0a9c2f580f702e20d548d8417181ee0e5c1d6801f00620ebc50081710b6a16942dc8af315ce29cc39b8ac5099612f425988e305ea2a4c55580b9079a3e6a0b8ca01030203ec56c868712f606bc0df839708360eb420984cb158a12e429b900d02e214a20dfc3ad0762238c0df84ad0d1e122c55580a901be13045ff8fd2837f238c1d6801f00622a4c17a831081f7)) (q (ReplayFast.packedGroup 6 0x29cc54983b715b100ae0158b03072e032c1c68afb05c605c456c86790356203c0c241ab80562c0c1cb80cb0bfe0e3457d82e302e22b640d5825109622aac33c869f16d247344a28a2106da09e407287d3072e2fe40ea85b7052906ae57d806d072e0edc5498d6f112a22844d490fb030a2da44a291cd144206ac2548aaa83571a7c07292f5072e0ecc1d781d30b2e09840ec83cd03d61264287933e830b2fe430786270c4607ac13081d910ad05c60d58397071a032c0158b0317f2166413085ff15f60b8c0b88185052a075412883870c4e320c3878b690da6143c290894514422aac1b68279079a03945d841ab872e0e34065802b16062fe457d8185052a07ac0d5826b135d06ae17181ed269e068c32681aa83db0b8c3da88a10d660ecc1d886750402231c51041d597f2075c0ea82610c4a07aa0c2c3970b5a2fe20b8c0cb072e0e342d58bf8819700ac581839707660ec406585b10d1a166c2d4897b118e2b9c1a682df03ae288435184b3099609e41b48aab11c6037c4ea87ab03da131c5ff40cb805601b41cb8ad901960d342638a73076e12f454940cb80562c0c2cf8ae715b201b41d983b10b6a16cc4bd8a73076e2a4c34788c71442075c351836904f2131447182e100de12b455580df0d3227fa05dc68f019500ae1cb83b3075e1cbc05d8171005609644838c11069a429c64185a9156e197c3698ab30b6a28444b3831d05be075c2d98a61063e1314468806f0cb627c4065c2f101960aa40c282aa84b300ac05d817100da12f41368259098e18941b084b3070e189c6418b690e1e1aec369850f099616d4187817b06da0ce44b08a87119a29ec1978a0c86730edc4b58acd11aa2a7c50a832f85be075c06f83cd04f22ec2187c95d14b229944648a5d1416299c16f81d70d02037c352845904f20da495b425984da0e5c396806d040a0962136c3970e5a0e341d983b10b621a342cd84cb0b52302c545897311b62b8425988c705be1a8c0eb8aa31432116406f827906d20b0441c8497079a309a015c0bb02e20e5c396806d00560ce425e826d061e302c26385a906c10c3e1cb872d00da107420984b319162da419786bb0996131c187859b0b5218c2187c60f061e29ac4ae8a5914ca297450586230d02116413c87ad14cd0c3e102862306de0edc4e5896b159a235454f830f14290dbe4e08961150e233453d8a0d061f1a8c03780df061d09b626385b504da29aa1b0ca7715ba0edc54b4339872e1cbc1d78c11069a271c2928a9b0b6a0e5c1a6896705be07542cf85a90b662adc5598a61063e0f3426292ef11a2219c3da9350805702ec0b883970e5e00ac1a689c7126e16d44b38397069a30441d983b10b3e16cc55b8a610d460c7c262868f11a2231c06d806f14220c3e13c8b22805702ec0158171072e1cb41d983b11816274c49f84bd09660dac5458aa30d4a0c3c56885b10d1a25cc26588c705be075446d8a1904f20c7419ac68309250c3e1cb872d00da0edc12cc4c714d500ae05d817100da00cc00f80270062131c0c489010b5200ac1db84bd120505ee49d83b7125d05c61cb8729122606242ff40c98192188c313826103b207aa064c1d3072e2fe41d983af0b2e09840ec81d703d6096414a40bb872e1cbc394838d003e00c40988335017602a41b08bf90bfe0a4c1a380c9019a237c067830f05c2287413c836902e225041c489bb0952148c90e8627154e098443d833882e3036c4488b6b0fc103261cb872f06c217fc05483350e5205ec4a0817106da03244fe82d70fe24d321b0c361098a132c266831f14c10d860548131072e0ecc00f83b10062412406784bd098212b4608834d11a21f3454d88c70b3e0b844b386a501be284455b81d701f209e41b48698867307ac06f81d912e90cbe1c490aa817702ec19783970bfe1ca407b84a913fa12fc55388df01be0ce2197c3970e5205c62818a8e817702ec0b88cc1066a0e5c396842b0b3e16d42d486df0dba140c4f68a8712c22a0c16b934d0a8206bc89f87ce863f01b41cb834d14fe16a4153c3b7156509b603685b10b6a081656883b7151505c60988cc10d4e0e5c396841d0816104c13f869101d6155449289c302e21a9c36f850302762a2c7bf85a913ed05c62aa86a704fe03ac1cb86df178e3aa205dc0bb02e233044298181881604c420e84130aaa1a9c13f8691124a270c0a0806d075a0ebc26584c7172e060405b8a5907d643ca0c0c477119905c61cb8729071a03dc54780b7065e063c2ff40f7875a0ec45be40bb872e1cbc07b8cc1010a132c4f880bb14fd03de394838d0bfe27f405a80bb065e12fc5474085917e27b405a88cc80db0e5c1d6818102e20a9c18f8c0b080201b436f8b0280db03dc1cb8171054e0c7c60585a900da081438b836f14022b6416b832d04da238c05a87f1010909b607b839702e20a9c13684cb06210c7e153817104da06041cb83ad14ae29443898c4f148d0c466088a5714a21c5451c42dd837e295c38f8a46854f03dc34582a700da04c40c0841d08160eb420986f70dda270c62e42a7840a03dc0368131003e00c41e7420581ee01b4098826d03020e5c20d83ad00620814153812d0dee0d5c62e82dd053e31b418889910e46267a188c01f0062132c65a4205840a0e5c0b8831101ee302c2da831f0b3e16cc1d683af160629cc5738723158a) (q (ReplayFast.packedGroup 6 0xdbc49b851312650dbe28b851b15350d1656e8a9f0a3624ea19bc3b714f50cae07d80b883fb096c07d8361072a07f43b383970e360cda0fec71d072d03ee07d81fd06550cf64e685f881f703ec0fe825e86730ce41f383e51ce50ce673583eb20f907f60fe80fb0d52107420583ad07621b1c13f833d06721a545ce86f106de122a19cc397067207f407d825b040a1ccc1ca433d86720e3407d82a1072d0ce619c833c84ff0ecc1d8827e867b07f41ca817906210ce60fe80fb04b605e418882050ece0e5c3988337832202ea0fec3cf03f90cae0c8802a84bf0cf41cb41fd805603ec616839681f709c413a825b01f600ac18c8311063a42f434b817b072a1d9c171836d04be0cac4f68a8303fa09ac4cc41fd8fe207f2195c25b04be0edc1c38671031e0e3a12fc697066e0edc4f6832b065a097c4cc4337870e0cac19689a304bf097448183b7121503ee13a80fb063a00aa07dc0fb04b609d451e83b704be28ba07dc27504b60e5c2ff831906221a4c07d83b714fe1cd4547431d8d260c6212fc3110055096e19c827504b6097c1a28337063a00aa19bc25f04b628ac530833714dd0d165158a6114ee1c8c1cb433984b628ac12f8a61067229aa12dc45904b6099c4df8995068a0804505425f84be29ac2158a6f072e1ccc1e6442b885629dc12982e714e510ae12f8a6b08560e5a22cc25314e510ae39083cc85cf1a2c17343cf8d260b9e0bc831884bf09bc4ae842b14de0b9c1298a73079e299433c86b3113a266c12f826b137e2d644ca442b84ea0ecc1d886a704a629cc34586730d9a282c12f826b137e08044ca43cf84ea1a4c1cb831914ee1c741e6c19114550e565478a6f076e2b5214bc32d052d0e3e46483b711a90e1e349869713e90dce1ab894286df226463e4369879a399a13fc27f0d2e19ca1aac32b13150d3635384d086871b1c3a143398e6e0e5a19bc735072d0cbe1d983ad0bf615fa150c2a11472292c3988a46854f0a9c0df8a38865328cc2898a5685e30bc44bf431f863e1c7c38c8ac0863f19b455e431d8d160c62188c69506310c3e1f38e7085eb1c643988ac885e7343410e8ecc85e30bc428b891e85e3143c28980e912c50ba640d886885bf13d43ea40e987620ebc07484a685bb0ba41708a4a805700ac1298a508173094c05c8b0285b3145455742cf8dce3b420eac04703a905c63cf8170854f14cc16e4295807e4af2149c2db059d09261d3824884db1aa436841e785d2079a130c045077509761ad894284b315d435841db83b6152212bc4430b29094e36c802684a30f941c741ed80722ab20f5c64b04ad077e6e1857283ab08a41ca41b180824be20c5c3a517e905c6028854681eb04e45f440cb80863272064c77112d6254c0d8894c81770a9c53f40278056009c0658a390176140447f40bb8056009c0648397019628e43958a470b5228f403680f5017605c207ac02b0192009c1cb80cb14721cac52380f50b5228f403684c5145e0edc2668a2a81eb279c1cb872b148e16a451e806d118a03d40b8ca2f076e16cc51540f58b5228f41d683b10d1e130424585b5145602a44ac806f01e9032e0c480270056032425e8a2f0a0623fa013c191072e02e4138818b00da05e41cf839b01920bcc35381710e161c3c0ea81f50726032c20e840b0066009c304860304a6166c0ef41d58836104c0e9c167018d05c613880c9083a102c209817104a618c42cd8603073e032a0b8c271073e05c20c5caf70e562b220b8c41d08161824065c3970dc63f3a064c39702e21c9c05c802b0196295c51c80c90a7a23b2064c39702e21c9c01580cb147205fc01580cb072e05c43938a39031200ac4958a090d7e0e5c3938a3911fe0ca401a87e10a0628bc1aa837304f202e40158a57072e2fe40648336830b06440c3890682e300ac52580cb872e09c461640b980560e5c37c80b918aa032c38881911495032e05c802b14a20e5c37c819118a902e637c8397019602e40b884bd031606140e98a0100da12cc26384cb155629cc47183b705b62b642d8859b12f606ac5734185897a09fc0c241d3872e1c4c05c8171097a062c03689f90966131c2658aa314d6236c10282db0b62166c4b98ae1035701bc1e684fc83172a4c3898a8a82e305c43898715157905c6579871f158902e62d985a901722b6437c806d0836104c1d78a73076e2a4c0d5859f0b6a13142568ac515ce25ec5ff8aab0a4e144c1e68e68817316a413a80cb0df20e5c38a8171156612f40c284cb0b5227d42638a65097a2a0c00f8031075e235406980b90b3e16d4566896b00de0bd470f41718b660e5c38a86f90d42106c20983af02e2062c0d58a7f098a12b446885b51536149c2cf896701be2adc03782e5079a075c9798c211cd2219c37e87dc835709d406586f9097a061426584bd13da06ac0d781d2835712f42598a7b0b5206ac0e9c5b512c106ae4668033003e0ebc0f0806f039a39041e6859f150d062e53084bd14b105c61cb871504ea032c37c806d08de0edc530859f0b6a299c4ae818513d606bc16c81d700da0edc0b887b503d10616353841d0836007c01884cb0d22249436b83430316033c2aa417190ce186c12e89be81971be4015806d072e29441888713097a291c51785a9098e28f41db8a2a805701b41cb838d00561be438b83110526302c26384bd0b52) (ReplayFast.packedGroup 6 0x11ec44e889f133622e42d08ae703ae00cc07b84ab0152079c5554033803e25ec56c8a01035e273a018c6af0062009c25e84bb01f500c600f825e804f007c0c38191004e2a4c1e58916803f02ec0698035003e02141cb401f830e00d406980bb072e007c0c684cd0385007e1cb803501a602ec1f1841d08360eb4019801f082600c4087852d0252064c0bb82f50b72168c2d784c1096e18b406782d906f607347c588eb01920d4423f4177817600d4069810f04e2064a087c39702fa021615385b3038500d601a80bb098e02141ab84bb0992007c018810f0de62612087c397006a02ec263808501a60bac1358254810b02ec0698035031205dc04280310992007c25d80cf06f60e1a042c0310992007c25d80cf06f61a5c20d8033098e16ac1cb832b037e16dc04281cb055a0d24096817f0302060c38e88df143a26ac0878ad48307289447389b515ba043e08780b7035a3dca0bbc0350062062405d84c9003e12ec067837b01a6295c4628a2f098e0b742588a3301be0dec52581ef0a3605fc495408592fe25dc38e8958806b062405d84c901a606440bb80350d9a12ec48188f511fe22d434481850526288c44b84c712260cac9434035872e02ec25d808502ee1b3435d819101a6131c0df803502fe060201ac1831496279c50488c50cf60c8401a93550525060e0d58af103061c74502867111cd060e4fe8a1d0d1219449aa803483032504495871d129105de0bc81770322034c05d8181072e0cac12a84c9097631f42db85ab010a09ac1ae8182837f2a5c547871d145d060e019801f039a06fc0648f8482ef0e5c14081810306064406980bb07c61b6400f803106560954135826f21ba0c4c16889250d2a1a4c00580d501922e5c0bb8e9c8307106c018817f02510606353868b1249034e0c081910306034c18a86f681a7060436380d30d5209fc102825b068e07f212dc189030108161cb81830d8e0814354827f0dde0f5c04c8693057619045688aef13f2156445e41bf8eae28241aa89e28303060c3638181037e0e5c102839f054108160c186f7040a034c35486c704fe02ec2db85ab01920e5c86e85b3030600c418a825b0a7609d429b8a3b203d09d61f1841b0746007c2098031075e408480a8fc10b9614dc721901f00b63cd421c92df187a1d743fd8993029a26e212dc99f13e2259c8788ac0840b034c35486c704fe02ec2db85ab0192437413a83110c720f8c36c81bf031214cc1cb86f9003e00c406a834701d21154413882b0e760e340fec38306b906fe0c186f681a709ac06941ab830a23d418d89e2830b0cb418b88f881a7060c36380d303031a2c37640d3872e086c0c186a90d8e09fc05d83e30db2007c018826304ce05e41508925062242f4439800b0992034c37b834b06b606040428b971d3a177475441838d521b1c13f80bb083a106c20580310c9a05e44e88311063a0d0c303839704ce245415090bd025e0a8400f80310992034c0c4847f0303243c489873311fd05ee413882b0e7505de23b91390a76234a074cbcd1d8d03361038d2881770b9c07d868b0d4e096c1d78179124a1b3405d853d099612f40bf84b304ba03342d4817b06c20d1428d8336819b00c41d7825b0306007c07d84bd019e14f412e819102fe106c0968803083a104c10281fd0b3616c431680cd15ee236c4b98a8b0df605da066c3af0b62166c25986b9097a200c07482ab030215bc066833911ce25fc54b863b02ef01bc99640e9810a0334473897f155e295c5758a97140a0b840d540cd8df61c847c0892b021e282205dc41b006203ec34586a702f2249436683af04b6060c0968803083a0eb400f8413019a097407482a7037e06340be82d9095a033c1bd8177010a14dc50880bb159224dc2cd86fb021e385c3168a8482ef26c40c28517123503a612d83af04ba200c0c180fb0b6a16a42cf80e902fa0b64256817b06c2145c05d40e981d2064c25c82d881d305dc07482f111a22a6c5088ab712ce2b2403782e50d4a037c4ff827906ea075c34c42f1875e14e417883290e46239c5578aeb00de0da2066c0fb04b6106c20986550a5a12b40be82a70b520332173c0fb05ce02e20c1c0fb01721a2c12d83af030e06241cb81830b520a9c19e831883070e5c0c48173030e03ec05c868b04b6106c20983af067a0c64296825d05b212b4066c0bb03061d9a05cc02b083600c40c3817d025206440c680fb04b60ecc1d88413075e094c05c8917158a25140668691118e2884087830f095a2aac294851504b90c3e12988e3122e007c01880cf152602dc5da40cd958a245c07d801f006203346608cc484bb09741f283eb1cd10976187907a840b096c3b382050e420d820fec90f11fe1c8448d41838e460d8207dc0fb072e060c12a819105e9060e0fe80fb01721a4c1cb825b083a102c1d6803308260ebc2fd832f0b5a060c37b831f04ba270c195826b15ae0ce402c90f307d62e5a12ec25d06b24372195c91b12261c7447f431f8dee4bb41a790dc83fb03ec18f838f063e03ec1cb825504de007c0c4832b03fa03ec18f839704aa0ebc12d83ad0d2a0ec42458c7d06e60dbc01981cb0c9a0ce42ac805909f50c7e0c880fb072e09c417ac31f15fe0bd457b438f83860e5a1c3c255072d0dbe07d8ad5072e2b7438e871b147a064455942d986de2b2416c894886df)))) (q (q (ReplayFast.packedGroup 6 0x1da4403876125b6253c2c08f268a53010c29491b30b0e48547948dd91e2d14a61f4842d147e2084227853b1ede02447b8436f819614a41b745419c4e284c73d452987f215b421383c300321d4c241846f180e193405980431802380423e914f043e066490a81411426381c786876d0ed6383c14786d90f521d2c3f590d3079606cc1a08b911c2648cc3e3436f9c2246cc51f8821085a0c0443684528197032c10f8e0900b60fa42f08043085a01fc4598fcd10b21db43b2876903c61d2c403876125b6490403980df158e334a065cc6d1c12016c1f48043085a0e9c03f876d0eca1da43a588070ec23f3496d924100e607940f186a301be3d3c02180cb06dd06fe0df8c5e89f710b4459807f0eca42dc8ee8807255a145442c888509f6398a036c28f027e01b228bc061008610b41d3807f116621643b28885216e201c05d91dd1ad24ab435185151f2e145c22a4513874e144a292d1c324ad148e1f28ed9128e3c02290d26116d9145e0a08aa08a271f544038cf48a070e9c15b4501888e404a16fc5cb05be43e227ececb0bae191c26d85351bde12c41f4882489f70cac72f44f985ee024c3e144f582a2444226ac127025223b420a91e689a3051458544cd8276125a265c53509b610b40208141242a4c0496a8bed0ec9130e246826d8a52135435b826c8767202442583b281cf018485b8807011a039c8ee43b387b214742c083b2897f175c213856d1e1a12c41df83c30db213642378019009e143472a81411c4512c6213856d1e1a30541df44ab8c8e175c213856d1e1a0efc1e18695003a0d141898ca6895344f43a944998a76399224bc4db0a6a21ac97f44938ee6202422a448b818a242223dd0b7100e11520d6c075035a033a0fdc5d50ba607ea09ac06105f1011e023813485430a84484446380c210b41d387ba88b3242422ad1dd15fa35a4956837703b203940ae88610f4510ae21683a70f3a10967be87fa883b1fec4038a9d007e016c402876300ea075c950842d2482037c4428c5e826b04d404b819905f61d143cd89c488371dcc40488211b961eca168c06105a1104e2e58f48881700fc410881f04e21b0c85b880703024b8c1dd8afd1ad211d430b44079cbe11a471743cb87961bc21eac5cb07a3416c48443cb888a0f2a1e7cfdd08d241c2124c13d04910f3611b9046875f0ebc77243cb89d6177c1874395872a3a521d9c6f905210ec622983af8c823ba21d6c3e5085a2d2c3d983ad106e207a0c2c04b07ca06141d6c42d07ca012c60143a38dbe06b42f843979e162bf21cad1d1216e207c2238f04871f01e474c43878c823a621c1cecd056e3b221c0c6411bfd046e0cc82210b96432c08d87d886eb208440f90cb216e490c8ee82f722350dce21683e5238d0dbe05d81be86d31a8c35283d086c3490429f91dc86af1114940895686ab17543ec4351888e3ba21a5c4471cc90cf6410881f0d86201c1dd8a9907a90c4e222831306790d1e147806c868b16245d0433d888a49fc866830e866f0eec1dc868508e2150a197c22301010cae222842d00fe22cc3b285331b790c7e320831e865303843e54321844e01e218fc53b21d10c7685b881f088d068611b81a10c15039e0a8823b16c5007e00f80e68633007c8c841bd803e06f218bc01f12410c4e00f92308623007c8d2430f803e1092048c5c90c7a010c11691b3127a1d9451f8d231aa901e60488079088d0bf62aa85bc85eb08cc2b782b521d60bc690d838085db08746a742e7a66e0b7629d881f04ed0b6621986410a761132168d27122e10aee65b8938855747449038938854f0f94216879d0ab2012c4a3863918050a86486881e85271b8c29d886b25550a060ab8bea84ff111c371853b10d509f6893910084f7136c29a850884f3004420342759e6e2ba2124c5d109c20bec3d0824884e300f402d83a7103e02ec40f8253100e1a8c54e426f8d56247212fc03d1042207c41186c30ec20eec1dc8075034e305a12dc21d019d095628a9240840b00f421683e9074e208440f90b7100e221457e91dd153a490498a82450c32091c07281e50fb20bf41024253807a016c21683e9074e208440f8823216e201c3b08afd23ba2a74920807503b20ddc07281e50f021f743d188670b0615143ec926109c20572102c78109c2356a0fec5351bbd07be01d80c483cf016c85b8807253a373c54e41cd82ba13743d188350929070e01e83e9043e45d20dfc1990442172c51a910a835710b41f483a7164106161dd88850ff5060e10d80ce830300fc0bbc42d07d21ecc98a8c03247e283c40f88230d0a11dc2a088070ec21574920829510b6037c17287fc821f3ffc0ed85bc81f7051453840f78c821b7c29d897908a5034e02a8433007a4c5c69d845123f2078c0f28821103e1f7c86590b70116036c1bb877d033208842e592430bea17cc35f867f0aa2213c1d4801508c6412a067c2431a6a353a064c4a30ca9031602a8433103e208c85b8761011a022c93e918d048208f406d87508183051c13240bb84f609f439e40b98d3a0bb4155408582ae10f409d919680db031400180c0806b2a744a8896c80570fa48794027885a4b7c94b401f80da007c013802a806710b413b91f707a900c601f9050804f094c013801f00622bec260801f017100c600f80270d5e03ec01885b7098625ec47185ab15b2) (ReplayFast.packedGroup 6 0x283c410881f0d4642dc40380bb15fa477492082470c32036c19e87d886cf0fa43ae8761110a2c7219ec45f23d5076613881fd07d201b40ec8e8d0a7a0cf41fc8e951d2e192c74c853b0c822f3a0ecc27103fa0fa403681d9067b0d7c29e8c4b1d1a0fe43a98c0708fa120c7428e8b055a0a3c5d182a78a763a620ecc03d07d23a5431e8939262a20843ef82a6822f076401e83e90f7e1fec85b880723ba1154215811708c5076601e805b07d210b41d38ed907760cf485b88070176095457e91dd25b6490413b815b02b21a8c0ec85191042208c3ec87610c3201d442b81e50f050cf61f488a684e30cf40fe83e900da10b41d1836704e2113c29d8f0086cf31fc63d820506cd0e8e0fe83a307d209c448443b384e222320c1c18316090e8e1f4836f110a229a1c3c3f909ad095685b880704aa47721b7c3e9085a0e9c507888d103e42dc4038afd23ba490430c85150a32113219ec1fd00da0cf41b74367888e3c0219ec03d00b60fa42168c4518923a4c48485351042207c41180331baa1b0c40387610b021efc1dd924100ea3a542a6849103c207940f1864d0b7a17f419e84c71d321e2c4d489d510ae0d9c37e860f0c7e1c3c5f04373870e0dca1b7c1fd07d201b41b7864d085a0e9c7468e93121214d426d8821103e20fc3ea83f90b8e12c21b7c06d1d2a07f403683e9085a0e9c3178e92854f3a641d1807883fb01b46f781fd07ca01b41b782a71bf619346f483b31bfa175c173c44505ce37fa1d9c36f085a37a403083e5074e37fc29d92f71b6a00cc6f58821103e11a485b8ded15fa18648f742a786de0f943228dfd054e37a21b7c3e51bf20dbc6fd864d1bd2018476c89090a6a2fac14083d12272207c01981511bda171c6f590b722222bf420a8619266e37f21b7c3e50f7e3b646f441fd83fa01b41af836f1be637ec5fd8de90c9a15b42138c07160a11f40308753078637ac10d8483229e033c00d8019003a3c346fe8345079644f46fc86cd01c230c441e8ded216e32cc9a9438188d237aa1b7c3f91be507f6036842d0442172c6ff853b0387190436f87a6822b0e04290406d9b7601b2065c21f253d01b603680cb03fa0d7c08a81c3006a10b41f4847906de086c1d98b29242a123c6038cd11609123e7e184691f1911e601c806103db0e9c3b28a3f100e02ec96d86a303d90ece6988b05204d0dbe01c83e900c210b41d3896d26ca1d9451f86390176150c69b81ec865713dc22741c387f2391460981c31c8e19342b68753084e301c23e8483229e0f0c70c8f0d003248541e5876523aa39220e1c2270386010470c8c2908d2153472589ad1c55070e3db8e4a822b0cac01c83e9085a00d40e1821b022900d6113803907d201841d3896d006a1d9451f86a3017607b2195c32b1c8e1d4c603846f14263862195c4cb1c32013c24281070afa392c71586410dbe13320fec0cb06be01b40fe8e0507d210b479c864d180e150c4b6821b160a485466841fd9c0a089c01c83e9085a21643208f3c838700e41f4842d0a6a07f448483d11baa20842e380ef147e44c48508b291f1a04c44948fc2822b14d445940cb80da346c68f8f310196403471f83e903da28fc59492151f7a11a47c340cb80da347c68d842d1c7e0fa44248908810f06642e58f99010e085a036c0cb0386087c036409182122b6a043c2f7232901b6065804300fe1d9485b91dd02a22bf43b590d30ed21e1c3b687a9022a02cc03080910c9a1d4c603846f06560dbc29e928908fa021c713806d1cad021e021808686df033c2a0432b87f215b421383c30032175c07084ab097d038629a84db09610246021807f0eca1dac8698061074e024406781991cfe1cf4325809301c214f4740853b057e04641cf8a3b1c6e04ec7e880970e5a3894194c14d166104661eb82390dee1b8c5c940e18eca42dc8ee80e1012639fc619815115fa08ec51f88210ed6434c03083a7017610b473c80850a6a136c45292ff1c6e0ecc2e385d50ba6123c1b7887f0c8613441eb8149024e04a447684150c650246021807f0eca42dc8ee876d0e96018421683a701220cac18a91050332172c921873d0faa1b1408c832886571edc03f876d11f608e423c864b09860cac29e86f7137a1b9c37a844b172511e621684788987130c216885f028a0c7c73e44c3947e20843b590d30a6a136c97f80fb13dd11e672b8145063e3a0a036c199047a0a3c0368abf03650456065811503870fa410f8516837f0fa421683a717ca28fc03e84f70fb2184c3088afd0a7e4b6a08ac0cb022a06fc10f81c30bae010c03f8765216e47740a88afd04761dac8698807147e19341af8061085a0e9c27d8c1f07c6066439e84791cbe14f422280e70c621c1c2c085890b1e0f6408484c288f342dc8ee80e101263074307815115fa08ec4108061074e02ec216850f010a14d426d88a525fe38bc1d985d30baa123c1b7887f0c861344726814909a90dbe3f6877f08f2284a0e1c04300fe1db43a58e511cc506fe7308115a3661d9485b91dd02a21db43a5822d00c2010c21683a70332172c921873d0faa0bdc049811509b204bc71740cb81960dbc2a281c30a5233bc307805b07d2010c21683a70eda1d943b48a3f0e96201c05d876110424b6c920894f00e6113c48486a303ae037c0f2853b037d15161f4842d0c9a33bc2a1c05b0eca)) (q (ReplayFast.packedGroup 6 0x12342c088f10c6108362b18445192e14cc2e5904b23de13642798ebf25c6059492b8ee90a5a126c58c870307a5066e0bb8115004e0fa4072802b0c1e172c21683a71042207c8f7847a82ef045401383e901ca00ac21683a70b963a4c222853d1d32190429d819b089a207c27088070a4a3a1a08ac02707d205da013c35f00560f240368115004e43cc5fd8df91116111429e85630c9607e40f7cb19095a079e89e87030ca9009e08a8de901ca00ac1d38df91bfe172c222853d0c820b6426c8026822b03941d385cb022905de1ea80e583de079c015860f02ee320464280e524ba09da0bbc06d046600ac2eb81ef03ce068c01f81770c72094c106856f229633cc16e420d841a01b4119802b0bae07bc0f381a3007e05dc31c83e504a6148c780913925c60eec2228ead08de15346b38107149a0a7c302870315f1083603682330056175c0f781e7034600fc0bb863907ca094c76c83bb0a9a452c67988a683df37ec0f383e504a600ac2eb864903de0b9c6fc41ef84a6079c1f28ed9005619242eb8beb0502242489c81511bda207c6f59337082a44420f3c06d0056079c1f482a683cf094c15582b91dca321c129835f005601b421681e71dfa111429e8f050a76113c40f880725be35a4206841f09d613a42c0833108e646ac89e41e780da00ac6428c8104a601840d183a70a1e0f4429a89090b8e207c41190b7100e1d8457e91dd22e24ab46b4823b0406083c10681511d76123428d858104d6079c47680c103de3aa2135c50f066e09ac1aa88ed0c6e2e1420a84c9097606248888b0d170e2c9405b8ea886ab03045b98ea90976305c5ba433784d6143c5bb8b54857300ac036842d231e175c324823305723b8c77484450a764cdc92442b998d2175c030806d085a0e9c0ae853509b6242440f90b703ce4cdc8ee91710812105432c914b02a23acc4b486c7050a04c409442ab805601b4153cdfb231e37ca129c06d00563a541298de9188a312430780e5054e09da129d18f1d1907668f78e86839b14d444d40e5807e016c1f4806d034610b41d3882110461b0c0c281d90ec24b8c1dd803300ea02b623a84710f5900ae01580ad1e06193c01583a7085a02b47818dfd07d23a5c02d888d23f2208440f90b7100e4774920837701ca172c82591ef0a420732015c0ad072a172431e8361005624e419b8821103e208c361876105720d5449c88210d860e9c15582bb1d1a3a1c89c8252857301b41d3836f05723a347438ab125c644e4077846f26c63a121b0c06d03f20d841f48de91bfe0c748e8436180da15d402883f907861024614888b0b9218f421683a71272208440f8799100e0cdc02d8a0f2482160424685c1097a140c1aa81ad1e8a495c0a88e8522563a1a1aac2ab1d250cde1558de8862737cc76a8df880570f24015427182920c1c09541ad87f214f46ac83c2815b02b474b8c8d1912178403681a3085a0e9c6fe83e911ee3b9c01f840b030209dc484853b03b210743b9880917ee4b8a056c06d0ade17840d1842d074e09c40d683e900b608cc3268b6124360c4c1b38337007e2ac40bb807505ca22143fd881f25c60eec9558685083627ec00a845d015a036407c878b0f22027442a855d0b9a47ba19bc3e9085a0e9c8e885d10ee61dd485b83d123de202c40f8ee31d6649049558165243d0c4e03681ad04e217840d18e8d030218fc74c41ad84e201b41e48df31bd206b421683a723a217443b983d123de1b0c6fc8ded22720e02138c8f700d9094e2348e84840b15bc4f241fd80364aba0ecc03f0d860614971833709e61f620d6c3e3226e43ca0c2c4df06a9057621687731012208476b41179f1e37647e2406d83fa01b408b815d0a1e061441d853b1d9d06160368117035a3b3432581851d8605740fe83e906be14f400c833d1d9e3b2c40f819a835b07f40368117030a3b0c6298c5707d20fe41558ecb0ada109c1e18037018a36d47674185822e01b4744415d80da045c6298c5703fa0fa4764815d007e122c744415d822e01b476481fd07d23b0c0ae8ecd07a20fe42e584fc82bb183c08b806d1d9207f41f483a712120e0c40f411783fa01b4138815d022e06140ec864d07d214f40d68361067a0b720d6c53d007a045c0c281d90c9a1784287805b07d20d844a3833d10764b8c1dd91390eba0eb427984ff08363ab455880750c861e6423481e510fe3afc3c793250bf906160ec805b030a0fa401e81ac83b3143c153883a822f143c0ec8205022e497441d420586e63a520ecc3e90c8a00f402d8e95030a06b61b381ac82bb09c40fe806d03b208140ae82530c9a0d7c1b080198ada109c1fc83c3003a00643a984830bae0d141898f0c86c30fa42168c89191a0d84783425387d210b46338c6304a6113c29d8ee882bb08140ec827103fa01b41d983e9085a0ebc0ae8c81190a3c141b0c2530a76113a0aec3f90a7a18e401e805b07d20d7c3208f07192e111419e875d00e601d407781e3072e08ec0ae8ead009e30a42428b890ac2468c3818ada82bb0e5c1208c951922143c1f4842d01e603c43e08ebf0582495c3d2848d02ba0d8219ec4451b79091e32780d2840b076413881fd00da091c10283f90a7a00f402d83e906be0d9c03980ef0d5a060a102cc6718c608141a842478a1e00f402d83e9085a0e9c1b3807300ea07940f185e3111a) (q (ReplayFast.packedGroup 6 0x4854019806d231e3eda086c10d04d600ca088cbd107ad04360728027006601b48c7826100e50396019806d18a203940868027085a0e9c0ba876d0eca28fc47d882102e201040a0831f0f8a05da072c06d0066314408681110c8201b401980e507c615d4297864b03f21714256805107861034204815d00c2009c21684bd1c5201040a084cb232e49a473e4111885a04443b68765147e23ec410818b057904460ae810d004e10b41d381b7154a38a411385cb0222001429d80810a42385c0d084528317009c086842d074e05de16f930082e305c47134175836e062a0b8c63d05be4ba20aec06d00663144013810d085a38040208141063e3852086c06d006603941f19137004e15d46148e25242a1d9485b810d1cfe4744036803301ca0f8c89b8e10821b01b401980e507c644dc01385751852389490a8765111611bc5098e790082050402883c3081e10342048c35040e10b42b1913d0e063844030919701ce05445c040e5874e10b401380e502e204344108a3f03d20572086c171021a4a0c49c806282e3009c072817717ca05c4019806d085a0e9c3fa817482ef05c4086819b1cfd05c608680e50066009c036815d250618e40bb92150eca221461d81711cfd05760138821103e28fc85b921501ca04348e88e26821b043430780e5004e10b41d381ab250619040eb81b71c5204440f487731012057422a41e9844e0444040813112de27820ebc42d0356113c29992830c7203943b2833d194d06ae08680e5004e10b41d38821103e28fc85b91dd02a206dc0d58a3f044e0444825808109b204c485689e0836f010455241ab904228fc08680e5004e10b41d38121044e172c5528e1701020f4400281a182620dd4711410d80da00cc8c78027085a0e9c0ba8821021a113a0bac12102ea01ec71b419b80661fd40364177806601b447b8e2481cb03940bb886d2505048e03d81228317389c0c0c3211c5105de4108a3f01ca009c21692150b9619bc70083d11c0611a470740e581ca2084708803300da4a0c31c8233165a18d4216844f016614ec621914e81cb28fc0728e1082eb28fc90a8e25186a048471b812303420f5a091c0a101660144118829f041a153c2b4922c82431e6451f813b09c247bc2c380810412000c09140e580da08cc019918f0c6a15ec0598051004e0f2490a80e503f21934898875521862ea42ed85d90b2e43dc17e40e58166039208ac1451c3503966008e110336380206fc0270072016c1f4806d034610b40f640bb804e00e402d83e900da068c21683a7103e208c85b880701761d841b4924c81af08ec01ac1f90c9606da019c18b07d2037c013806d00e604c409d80e5046200cc457875d0ec20d9c85b880710461162019c0e501ae009c06f818b00e60504019806d034600d47cf40e5804e037c0c580730282051401983e9085a01840bb8d471a8614d448492cf103e1c2441140d7804e037c0c58073028204ec098803307d210b401c806d034608dc66d8cd701ca094c5f280c50656035a072c02701be062c039803302ea01b4119814102620fa42168121103e113c29d8fa280670fa42168027007201841d3875b14fa0a9c08a880701760da401981ab20ae039423d4033830200ca0c5c18b03d239840c5806d004e075c11380810eda23ec5ae8e6483d3037c0c5806d004e075c216823303d20f8c0fc864d0eaa0ad42b793451ffe1b6490d86b91cca14ec10182770b4e0d0c14284471cc50a160c5806d03d2009c0eb823303f21d5415a856f268a193490d83e31ffe1ae4732853b04ee169c726914b0446479c040823b229909de36c8e1d055201041ac82c713924b52101c8211c6a28fc41f8151242a3f4470e91111c5d07a60c5806d004e075c0f48e6317ca28fc90a8081195638720f4c18b085a175c32481e90932113a0f4c18b00da009c0eb8821103e28fc85b933701022bf42228203114a397a0ebc145027605047268e2f04a238720c5cdbb004d04864038d690b0242dc8ee815115fa08ec2eb8649266e0a4420a914b0cb21aa43638285025104561f28115004d037e013818b024201b403981450276050479f8f2104a23c3a039c0270072016c1f4806d034610b4850888f0eca1da451f88070ec2208492092db129e01cc48481d705ca037c0f487ab135243ec24a865709ba144c2c1418b9c1204860138059008a0e9c090805b030209dc0198d2710510606013842d031601b40d1818107ca13dc27f853b0a6a4b843fd8805100e144c3b1924125b64bc455880df03ae317a090c2ab004e05141f290a51c02048470342ab804e48ec51f8821060209da11bc3e9004e01b42168237115e1d84411844f0a7609447ef4121804e01141f2813100da10b409d82a7043604844028763115e2784128c107038900ce02d802707ca00cc3518250854f4a1427f88b6831710b41f2802724761d944038369147e20843b487ff0ec240fc569805b0316233a140c29f029a49e2135cc5100d909860a08f1684a705047d0420d8cc643dc64f41a1828a0cba0cdc6350912120481a84270af606820bbc145028204ec42f8d0b1f2104563fd881f25c213fc13b40e59db20982015d137097618d2013c115004e0fa4072835f005601b421683a702ee066c446844f0c7219042998f01088a0cf40fc87fb041a1dcc4048afd23ba4ab46b4823b02a2) (ReplayFast.packedGroup 6 0xa3c09f800e827314d426d89dd25fd04860908820826b10bc2198f568203013414f814d020249da081c821107e0732072c04514a5038e09e87928103020474840ad8c0a486c8fe400f801e030a039c47700960a2c04187650ed21e1c0d44047804e02b47488027008e463c0568ee1046619242eb856f16c2038c2d38ea500e637da071c5d7008e08cc2b78b610eaa192496b8027231e02b47708df707ce1fdc6b340ad808e463c0138081008e1924056856f03f2430c1af82af04664b5c3aa834f04e6310437485630dd619cc90d8ce9058e463c24f856f046607e487589e50206237403a40ad815a011c8c78027010102b605680270132011c8c78027054e05143b2923b00fa00e472e40ad815a011a05dc0e5025d02b6119918f0c9215bc96b875503f2486c9a290eb00ea0bd40a382a902e60b148fe407580c2009c03a8fd71cba05dc833407580c2009c1e48045046e002c042825c80bf413c28640478c92011c01382351e76017c7708ec7009631e41af839f1bee3a4402d83e701c6053405682a70eba1fec14a8075077203bc0f0846f04e614f406881930536059c62040ad804e017c2eb8649008e3a4411a8f3b1dc237dc1f380e31d8e012c0568eb702ea028433187fb15020eec2a68b610e1a359a056c05f004e3bd40238e91087208d479d8ee11bee0f9c02d8ec7009631cc1d3860f22e2055c3b9877522521b0c40583bb07724b6c0c280ac80bf011c02f82351e76009c04081350176010c1538460826b402c1648e42817701840a48649046a3cec01383a7008604d472e821f033201fc3b290bb216e1cf411d91dd0126054405d4135808601843248149074e087c0cc929f0eca42dc39e91dd15fa024c0a8823b01772a040948415144e479a02fc047046a3cec013808100be0a9c3b280bb0072161c135405f804e08d479d806103164c4c3b290b723ba05740308027079208dc005917104b9011e1af8027008e017c63c8ec7026a00762eb86491e1a15b41fc801d02c2058c0fa900103363c7a09ac0271dc2009c2eb86491d22012c6fb8139026a3bd4222846900e63a9209cc19907ce018421c804b004e31cc63b810b01320e9c09881431d4a041c0ba875d0ff60a5403a83bb077207842a685530d0a11bc238919d0b7a16046b48809002a061406c8816826b009c2eb86491d2237dc04c8135107a082209ac4db07ce10e4013817504aa3d1c752405f80be011c01380990c92175c79a814511021dac86981ab01033d3400583e71c19017e02380270132017c0ce81450102175c3248f0d06be1d9485b91dd15fa054411d826f003b15b4213875307f20f0c00d801d068a1a5489e86cd26a5017e0138099028a017c15384690eca09dc03e405f804e02640a2819d004e0a143b590d303ae0f24005825d00ee200a023c0270132011c75b8fc1028a4c4c3b590d306be192401385d7046e3f5c78686d9003208440d04047808e009c04c86490bae04d402f8ec71d220bec09e843900c209f40a98155180e009c748806118e631dc77082a700961d743fd8df707ce0a5403a811d85ca17f40f1869880bf111428785d70c92009c04c8139033a07a479a84e12626010c17d8a530eda1d943b5823b0e961e5c40390d30c62173c08e8da71eca16041bb800901361b8c1ec815f0a12142c3d1883500bd07a622286490bae07a421391310ada3c3402783c7078612241f189811acd07a601382a70eca0a1209ac027013204d477a82031d2104d60138099033a04d409c80271ebe3cd4989876b21a6378209ac139004e094c80f821126261dac86981350ada3c34027828d078d04d609c8253004e0f24833825d0015011e23f8047004e026409a819d03d21d943cb82a712aa3c4a153c807216e19242eb844524fe0d7c21c8061266e477457e83e302a208ec31891e70b02163c2c4870707b2123429e810904d90a1694f80830086402a09ac3a71d8e3a9409a8e9084ef010c0208f8883d3020c593804300823862023c027013207a40138099074e01840238061004e02641d38139033a094c80f8aa11f5909ae11b8fd684a70b4448680030eb108de00583e71c6507a6748819d1d223d7c78984e503d1011e7638ef51d4a1394023420d827a3ada104cb0b1df5080e09e8061087204420f6c731166907a617d8de283af419c585906c837f05a444441b78db206820d5c4271e1a0c6436c8f5f09b606865d9850a80e70f9c039419b8b1e49620c5ce431f82407c0bbc039010905d685b933723ba05c620a84f482bb4a347eb411185f604360ab827c81cb24548f340e3846a19242eb80271dc23a94024847700e6111432c8ef50db2210c77d40df85d6064a05dce33247a3972039d3371e8501b603d8577061d00ce01f83330775009e01380e500720fa4019806d085a0e9c08680e301be01cc4b680bb242a161c228844f121206fc29d84f70222179c0b841119f721fd484c84691fe9038e07283e9085a009c01c83a702ba038c0138175028a00cc03687f50221038e0138175028a04ec0a08131079200cc0368f1703f215d489b8427046644c415a80e31e12107c163417580e603920b8c7d9092504361d3842d004e03941f48039021a057603982270b962a944598d330ec904360728027006601b40398145021a463c088410d804e03941f4842d021a037c05d844f0a76))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0f082730476092c4db87730d860eec970854d08de486c302812d06920414068403380aa44a401981510411009600c801d01d202ac11a86491d8e34b402390150bc203342eb923b207e1dac2a690d30c0a409436c86eb0dd2265c80f84a1014619cc2c9854b004a0f82055c01d00323b1c04c81451c8600e403e8765216e011c80a8f35161e268499e401d808e00640f48eeb0c8e399c6cb8d931eaa007411a8f3b20ba0e9404dc31500aa00f40cc821f12da1db43b2876921761ea439e87610476090411e809b03c20e7c139409b843e066401e88cb036606ec05582db01b2115a00ec0471dd6399c7aa8099195a1dac86987690ec21d943cb90b70eda1d2c0a282290c8e00f42eb81eb013641742b6801d1fc213840dc83e3008e3bac04c8145003a3f8417d85cf1986365c6c9874e803b011c6cc8d950039026e0238e671eaa07ac0f28229195a066485d823d04821db43a587a9028a015401e8d971b260e940058f9900de06bc479873f1f4a11d423881070342051c7f082fb013607ec10b41af845206bc1db830321023e9403b86e320f640f42348fe083d7066465687690ec21db43d4822900aa00f402388cb0366253c2a6828f07c63e940f5905d084e2c020f5c03d195a1db43d48229033206cc147828900aa1da43b081bb217608f41208145008e365c6c983a51f3203644ba41e983d2006463a86470886175c2c687b924fe019a0f4c019161e08ec67b81e307c6002c72e83c11e99078e1af86470886175c93f81ea8373109c301828d077d017e51f8cee8033017c00c80471c8206e467b8e3e837319242218def1826178410381e91c0a078c29a84db1d62386421780450bae4aac4598821103e086c51f86c30372161c1dd81511c5608262a6921b222107a64d08e448033017c02380191d8a3a240f48443041233dc76142098c9214d4287805508660fac0d58d8525663abc0a88821103e1b0c85b9139253a3a7411d80c111da479a0f4c0471d8a268476440e1a1a6038200cc05f008e07a469280390bc2081c3248f3300aa33b48048019202e021400e8fbe83d3017c67681e909b614d42178443161e33dc2c6823b1e622ba41048b9e83d333dc4d0900c83c70f8c0f48b0e83af014c8e7405f80be110c2eb864924fe17841038bdb0b1a473c1fb81e280cf473c03381d684131be43bb90b7109a207c28e8909091a0f8c890420390ea0fcc00b80210f1907a62c688ab03c7093493d81d7a33607d435c85c2837310cc85b88190a3e4a3a0dbc53b1cdd052e4de84491fd104760a28f92812320fc07040198bc2081c00c405f808e047402f814b008602440aac00b07d609747188e0b02761384219853d1cde14ec87492d51d621b8c3968e1f1c9e0e7c1944091808e047402f814b02aa011c2f082070bae19240dc81d7165204ec270876b21a606dc04880191e9502462228b290ed6434c3b290b709c204ec32483e30bc2081c02385d7086626dc11d826f0c6218cc383870303c641942c785890a76436404841e38bae192422286330e06109c8988f0d0ada08d43d841b7a0be06dc78641b98bc2081c73480191cb505560dc85e1040e19240aa8f4b00323d5a0aac64900861784103860f086601540f48b2902761d9451f91bb232e1e5c41081e503c6054c0aa8c3725564a2c29d864310fe1e046b980191b3507a632485e1040e075e7ea80191fc506e62f082071cd2396c32480188297011c0a5804319da057a0a5c0470086052c1f1815f09b614d42eb864903722ca409d87650ed6243486984b11e9506e67ea91311e1a46bc10d86d9195e3de20afce3116ca382a0a5c535085e24244598821043628fc2c38f3b1fa9017e0a5815f0086002c10f825d07d6011c03f8a3f10421dac86986491cde11a429d8e1f028223cc02f81b9046a393a0afc00b043e010c03f876b21a61da43ff876d0f52011c29a84db1d620fac70f8649028e041c0af8e4f046a06640d083bd0353413c0e641a188de0edc8db80d082bf1344401414b82be011c02181a11e96396c10f905f0866015403f84ed0eca1dac51f90b721a620844db808b04760544832853b25560f8c0d4823502963e6c0a0853d02922c7a0d4c5d7088a192431987030e0e18c42c4858f1aea17841039065206605145c8846f012314f404841a18bc2081c21383191b3a00720afc649085e143c02380430bc2081c2eb853509b606847a58d751cb6087c459807f057e1d9485b8353136e054411d815f1f36030488886d5082a103427786330ad610d448a415f828232bc832815f0e5a40dc1cf8149046a2c6a0d0c4db0a6a192421780430bae0684459807f07c61dac86984b08343086c79d411d9d1e31ac6378df5086600f40d08edf07d606a475a8ef30a764acc6c292bf1042208c0a981550d861d8408e927c8357055c29a8d84835301542198c6f18d6042c0d38eed07d60e942348ef31d4614ec12f92b2834f0fac1d2803d00aa14d44848d851042208c12f815902b61b0c3b092e3077649f423881e503c6069c8ff41a19d1e015432484330bc2081c2eb81a11d6a44c411a8ed305f604f408680191dd9068663885e1040e00720cec009232d057e76f905f20ca010c0af405f88ee017c4794185830a3b141118ffc830b087c2c8417589b614dc758416189b63ac20afc6e307d905760a290e8801f) (ReplayFast.packedGroup 6 0xb615a823303f215bc90d875500321b640238273005a08ec02b806d22fe26144de88870176039403a8e991e023ba46ff81ab1d7d01d60408ced00ea05ca040ce831cca03d471d407587d600e41f6907280db006415a82330ade1d54023802d03f209cc4f28b61243633a4163807500da02041fb8ffe80eb009c03a8efa81030fdc1ee81eb094a05ba036c1110191011e0fc89e521d6430c9a2839f07420e6c1bd86f1156a06340cf82d5030e05f48c080ed228a12b416985bc805b0ad411981f9268a15bc5b0921b0eaa00641398057005a45fc55a8985110e043c36c81f904e601b402b9345156a067c12783850de219a48bf89e5020e011a036c099020601b47708ef91d6e3bd47488df70ba20e94161406d80da01f43b290b704224b5429b82031ce22a247af406d8072011472e4047804e011c1fb80aa808f09a436c85bf0b2e06e40f58131008e01b429d8bcf17721c845e9406d8a76139c0368cc71be209fc6fe406d87d601bc7598b111da1011e29d806d25aa0ff4023406d807201147268cc704fe398a023c53b07da4b5487484e10c7e3fca016c1f9046609cc11d856f16c2486c00c82b50db21ba42d38ce9058e00b42de8fff025a076c1f183f70a66072c01b804702be01d41464047804e01b40238236805b07e4139823b13ca43ac9a2802d02be01d40b383e307ee0a3203ac0750101057e0fd8ef4805b00b40fc90c30db2009c0b383e307ee130425b815f00da08dc1298037008d059e13486d90b7e0774127838503d6059c036827483d706e41ee84b9032507265dd8bd50e3a2f5a096c6e9003209a41e681c921d60d242ce812d03d5080e29b908e83db04ec7c041eb81b207ac0f641df80ee423a0dcc4b3098e0f720b9cf5320e60a847ef416780da04440af81671f36417476f905f00820fb20b3c25d03ee136c4cb92d510823a8c6fa8eeb0ffe494a0afc53b0a6e41ea088c80320c900660888018822b050408a4155862a0bca00fc01b003d04d61f58740815b177c0dc40a587ee077a019c2211319006601980190ade191c11982b50eaa07e45b0921b268a0dec1a780ad218601345d489a50de202940b386c70a61029600c8033056a1d541a780a4806700cc088c8f70031033609a907b087a3d52036c20d027605047bc404787da4b542708fe28067011c10480190bae35ac119864703f209cc2b780330c5617141f1806d014a14f474d816502e6057c0f680c99de6002c83240a5803207e4119856f16c2033415a8815008e082487586472436029444180ab82be0442052c04704120064323856f0466486c5b085e104d6029423f811080db011c104801903f215bc32380330b8a0f8c146823304e618ac86185e104d62d84066824b0212279487582b50db2486c2b18ce90b4e0abc10182c705aa127c23680ed08de12ec0b3815500da07dc82f4033808e082400c85d71ad608cc32381f904e6092c2b78b61019a430c4f290eb0822486c3aa82b50bc209ac35c82d5006602ac40a834315f2220c0af81110a7a03220afc255028a0a2a088c1111dd641ec840905d02be0262088c13502220a7c0058236853f097440183eb1bea393c0afc22300ed04467a58fd52066396c82f8055022100ce00c856f0c8e07e4861823316c203342f08047041209ac139824b0d720b5408489e521d6486c15a856319d2169c10182c7093e11b4076846f097a059c019815513b207dc7cd41558412011c0af8155051b3bac005905c82ab006415a86d900da05520afc0190466191c0fc82730476011c104815f20f63d547f085071f49057e00c82b50db2011c1048155051a317410683eb02bd0556104804720be0554776428d8a6a0fb424b8b4716621c84779428b827a3ad2144c14525a90a1633086690de109f6476837f052109d659b8b2f0e422cea135c2071b290956769813b1f95094e2a791c0846f3bb47758e8f05423ad2106cea3026e3ad200fc46b003e129a104c2091342191c22185d70b1a09d2104c2b50031080e2eb927f0c0a1bac35e41f7807e01240228dea83db07b40fb41fb9d6e3a942838e9083db07b45a48735166507b639b81ec83ef2d0c5a08733166107ae0f58b970282281a0f5c53b20562eb20f4c5351e01078e8cd91db05a9073e1928098820b041404c41c7967e0e4a0e0ca8d03822f8c3998bc083831cb43958725177d06f65a88b53169d06e62759182835f121c06840e59fe241b40728efa834f040c04c418b87120e1431940bb828a02ea082c14502863a92081c145041903a61268169071503665e190e517ba1c745de40bb827a3afa056c649049a1fdc8f340a58bae192493f82330c0a029405d80ad01d243aa05dc2330c920b14066898503821812056c23301b205cc05640a5814a175c324927f0466181490d81c901d209340b180ba81d3074440a8b8e814b175c324927f0466006c01780a5014e071c0e7856703ee0744620870481b30bc430240cd8c9209348f3837d04e502ae0de89850c0901b60818908804b06ac0d3401d82d21c1c29540198156007400c8ec71c86011c80a84431a5a178406685d7046a0094805842722aa01b479a80550406062a019c38923b1009600c801d008e405401283e303c5009600e80191e6a390c05582350c923b1c01c8d2d0bc203340748025026204ec7e0839f014211a4540901f087a)) (q (ReplayFast.packedGroup 6 0x4a747a940c98032009c1188e631f42418c7ee90a10eca42dc3cb8cc31ea2032402a8433173e110429e84a1041e08047a2899d0a7641e20cbcf7d0eca4c9a0c8c4e10276499491e416f885e05ba0c6c53b03d1062e41084468313010c11691b312ca493a0c3c433085e3a4a0c2c6410a76089c15f417f82821b7c87181b10ed6101469e417d873a0e6416a417b82761bfc001819c81cf10e40734173854606ba0b7c4331a81059e0a29002823b43a4980811c82c74ba442e91b282bf0fcc0a68ce1009e041c242893508120f1426b80230b360f7a0aec22702b7136c29a80e482ab4b0c3b2897c826b00fc85141118b8e3d22035c2cd059601ac18b40fda5523f6a055c575015630a47d340ab8156284a075c14d126903960a2857901f501b60b1830500d903861ae81ce805f18c40c58a5e803f00bc00f40d988122de205cc3f70b1a170c2dd81e10a9a04d205bd07307d639f2055c46f111501fe2ec85db0951011e059856d08fa0fe435586a70b7500de80d9045051e3ea2015c5390bc2081c0328019006e1bec31f807f17c202ac00c806500fe00ac02340ab80ca02ac78640b58af62b7a023c191179206245a680b5065a0c6c5d78bb70d2e011a055c56d0ea60fe425e914f0d5616ea040c1551a1a3b6a01bc0ab016e019400c856d00fe00dc3a983f9097a219203fc6cf04d23c3201bc233043600dc1338080806f14e48d886a70ada1784103875307f230a4237914f095a3c3436c80371d9a37f47558edb039a0a3c41e8bab174e3a5c85b851b06a500de2b68427078600dc03f80e10ed502ae03280ab004e1784103801902b502ae03284270032116c05b8027226215b42ed8605226a1bc405587af0d16061441840b782ba019400c82350a72036437d811100560c54213823508b60e7c37d8539022202d65e48189031e05fc5a68b1316b60b841b680db07221fcc3c780fd01f202a405a80b7175e2f6407584bb0172072403780e482bb019400c80270c7e08d42f0820722622c141fc841714c636aa06cc065084e006411a845b0bc2081c06c802702b744c4582875307f2105c35588b11b5503661cf853901b104de09b81ed1d5504de0a081371d7903662f0820701b21a9c23e40bd845202f209fc63f08620372088c11117c20e34134933f0382316c139412d87fa4b5206ec13b21d102f6147813f195a1da43c387650f2e42dc3b687a90096025c05e80c301ba0edc0da81d5032e29b2088cbe123c22ef2087c05504b5040e37182888197050c75040bb8a76057203bccad21aa1342032c0cb074a02ec1af802d0032019404c810f00ee3a4477c8ef509b6033a07ac43f216e100c08940cf887e06642e88243043a2a4203bccad04521dac86980cf00ee39c2067c0190452077c268916d1ebd019606583a5017600640328df71d223be40678ef480cb00641af802d0176032c07a80651cea0c8c7064065819602ec00c823506be00b407a8065074a040c6dc809b1ebd040e00c823506be00b407a80650206012c76a846082070e946e3809b1ec503d61d290231c86407c79a80cf8876136c2e891e51511032e05d835f005a006407a40bb86be00b400c80bb071a0e7c065815b02be059c31f8431019e329c6f88df908a61b8c37d817a819714ec97d81110c7e114c4108827107e20ac081812d1da23b8c37191888177009c1af802d003202ec065815b02be18fc2188167019e329c6f88df91bea114c37186fb09b62084413881f092e20fc415881902860fdc28287390a3a37ac23786af091a041c26940cf87d636d440f88231daa033a0b3c4310c7e33b46538453104228fc14e929e82bf30940b38ced1cae39ec114807682b70e940ad863f0862057c6f78ec918ae314c01f83eb0a4248fc17f8c0282bf01146768e3d194e0572065c0bb06be00b411a815f0c7e10c40b780cb02e6329c2298313103d05ce02584310c7e009c00c83eb1b6a300c411854d0c0a09a40b98e931dda343c1fb8b8282e70fac6da88230c7e009c37d8bd71732343c1fb8e8e819f0fac74980551a1e033a065c4310c7e33b46538453104228fc065416f8c7e05bc7448def1d92315c629803f07d6031497f416f874a33b472285d10a41057e1af802d003230940ad815f02cf3a5c6fe8c8d004a3bfa0afc235003233b40058ca71cf6136c7588e27029a041c0258199043e01fc3b6876b0f52434c0d081a90e7d056e7668ced1c9102ee013835f005a006429d92fb0176044431f84531042209c40f883f105642dc40c8103025a3b446f98e8d18ce3b8c63186e309b6015437d8353039a1ce439d929d0a3a056c0ac855b05c609148d0412d88a6208451f80430cce01fa088d0712076398c77390110dc6051401e83ec8177006497d853b0222114c40f90b7017637cc7468da11dcd02ee00c835f005a14ec97d811108a6208451f881f216e4c4c05d4111846a00641af802d0c7e30948388d871ea2398c7739011007a01540428fdd029202bc04d821f131e1c844d9410f9c86407c763803f028a1b8c52441039ff640342688ec281eb3b8472e900b1e9a45b483540e596be2d5c5b340c9a0e23d4473192a91fb902ee8088f31151238fa055c635165a1b2489a40819786036404087350e462f9a040c0d917862f2438d8bc480eb12741ed406d829204aa016c8f70059011e36683490de1) (q (ReplayFast.packedGroup 6 0x1db43b2876b147e40746d98dad1b621d2c85b90d31042172c0cc910b0116490c11d815105ee03a40d08fe9029613840a9839f01363df406b81b9089629141318ff712e106e62298fd1146e17a40d4cff71195068629e84ed246a2e54063823903ea374206bca291fee3f32053c0a7003902ae09d92d4814f0064013835f01ae029c0d080ab2105035e01c80d70342009c445846f035e284c0c281a8835f061484240d786be029e29e84450c9607e42b1888b06ae07ba00ec019004e0d7c00e81af014e0d7c219818d004e172c0b38ec51de608840e140a7804e029c32080d6814f009c2e581a11dda192c0fc888b0a6a148455d84bd1631007600c802706be029c7778c870039029e02a835f014d035e0d08ef2814f009c219853d01ae14ec36f864108a6208440f87df216e029c04581512512007476281098b9608842fa40a7804e035c320853d0032009c06b853b0dbe029c37b864b17bd035e7798c970039029e219853b08a6207c85b80d7253901b613880a708e608c4276806d067628ea07ec03506be009c08480fd02ce3a5c7b687850f5e48bc00b846f1e32284c482410982123a5c01c81b9026204ec0a08f2b125a3c620dcc12d1ee1039611780e4836b08c43a34109804e042401c819f036a04c409d81411e4624b478841b5804e3d74096c53b0dbe04b418f4109804e0d7c0b38e8e803b0fcc12b84430a7a1284990801d0b2604240f38420835f059c77741a98aea30a47d541a18c960fd42c6857503f216fa0cfc35f02cf110c1f98a630c96163423387b900cd03f67ad80191eb1032e4d080ca81ef1fa419f40cb88860304064c3f714c50306325858d0886473c0338023049a09f43dc8291083e4b2a02fc22504f100d602f8df3035e017c6f980351d863b9c00c8ee51d1a10cc63685cb033203f477185350192208440f883f219642dc10b92a906a603dc17b8eb302a23b4416780c1019609ea07ec0271dbe268477340f7804e3b7c21980191dca3b0c29a864b18da172c0cc80c91042207c86590b72216085c954835304760bdc759815125762f6a064c01907623b9202fc03500be03247268e3f01ee398c0a2819f110103de0218229003239840da8e088193017c01a80c901ee03f46568a3f1042111c0d040fda2da3cfa07bcf311ff6051499540c98072017c01a835f019200647a8903b086601540a2919702a21934013801920c600e483c853b0206019426c853d15850326064802701fa03dc1eb9061195a1dac86989a120de134483b40f7804e1b2c8d98a3f104203dc83280f7137a26840ad907281fb40ec1148167039503268088019201e1b2c064405f806a017c71f8e0901fa398c0218ceb262103f671f80430032398411681b480bf00d402f80fc834345b47a9405f834245b40d4805f104106a62238f5283433cc42809163103d03f601c8027006a03f48048f4b20c60064830822d039903f601a835f01fa006411a8d871b063d44808839f0c9a026e02a8433062a026c10f8199131e25b485d836b0eca1da411d823d216e1d84139808b03c206ec170833481fb31b44b68765216e068483a8f4f1b021004221858d086601548e789a100ce1ee4045802320de09f420f8151025e03f20d0c0c912da28fc4108765216e1db43a580f7221608ec0d0864b17b609bc20f8f531342019c839806d25523f7a0d0c96d147e20840e040c992da28fc410900f01ee404a052c6db26820eac1d4865c806b00d41af80a5019237cc7468055034206a477341a186be0682064c0c91c1210cc72681450372398c1a58821147e0cba0eac5c90c7a249a0dcce4d00323984632815b04f2101a064c039004e03240fc81b90ade193415a90c30db207540a290a107da28fc410844720ca162c83941d59e7e2a2485b881f039f111c4de41b98072073c0a281b9214245a47a741cf9e7e24441eb40c98072032400c8755056a40ec14386d9028a0fb481e83ce819300e4013816718ca03247a59061039b1edc8324167804e3624831903b20ea08bc0ad858b20e1029601a835f014a06847738ed11d42050c0138edf07ee059c0138edf1da23b94167863d092e3b8c220853d0942495c75984e104fe3ba20b3c64d0391029601a835f014a059c70e9215033f28fc410834a82cf059c01390a10eca42dc0cf8a891e95067e0e6819e814b029470e8e631c12010400c8e6118ca06d63db8e64814b059c01390a1147e208405290630032418463281b4814b02940e6c64d07ee0722052c1f918ca02940e5c167214228fc41081c120e907260fc8fff0aaa1d520dcc63d200d00d60dc8034838303dc83c41b984622ff20dac0f720c900d61af80351be6068477381af9d1a01540d4c243253a42dc40f83508343009c76f80c983f2029632580a4806b0d7c064819f019200d47cf8f0f1c3a089c01c87b71f4500d6020803520ea3d4411387b720f1067e0cf81a11f3e244478741a1a42a1d9451f90b71042111c5448f52833f38244888e60806b48543b290b70eda1d2c0fc80270c9600d411d819f1c12398494e82272599067e5cf80a51e950326064819d829208c415a864d0ade07e430a40c998ba03242e884310462067c90a8765216e0684270819d0faa33a447741a19c5e2a24790419f9e1e4cac70e419d89c2174421892150eca28fc85b90c50faa2084100800d088e) (ReplayFast.packedGroup 6 0x217a048c0d50122386c90a8a3f1042073a06ace25242a28fc41084471d0102d690a8a3f10424bfc04dc0211cf1024610a808187e644dc040863f0122388c7078e45242a1db43a582ec81233cb47144081822a10c40218e231c1e4c6472240438a6a04e498090e908de010c31a8e1880e300dc6f88deb028600846fc84db00d309fc6ff4037806e376403481d5192638b427080710a6a19dc42f40718c7a10c46b8800721d101a631e8df11bda1b9c09e84970cee37e201bcdd9086248bc7088dfb07ae38dc1bc801d0cee39e200ed2c302ae1d9441e817b00fa09ec00083270219005e027903905de02d406a4013806a005c01b801d06be01c4009863d086201a474586e70dea017c4378e8721a60854749827b0262050c4968e8480d300840344071806e00741af807101023a5432680211d2600ac74c408180aa0fd401080810c9a23dc04d825b18b23b246d0807f01221dca04dc8f718c2060c76040819dfa368485b881f0bc64bfa038c037003a0d7c03880810446087c1eb88f71e5d0206010896d147e20842238f6f0f5e48bc2378f1b14263daa038c039086217446d0824322da1dcc4518a3f044648541eb922f11ee3e12009c3c9002500de01b801d06be0f24009802100d23a4c31e92ff104220fc1c782211d12222c23789891d3101a631e84311b4242dc40f818d08a5004e31e85c9086200e41138aa5127a01e43b68765147e1b9436d88fb10fa1d2c4109339181e114c97f82df00260eac1d4821318121fb4409823f115a218c36085850c3900de00e835f006d011e05080ea806f0084023803680430fd42208875094214f45318069004205a496981e2806f029c01b8e951dfa4c8c6d04037814e01c47b38037213501c601c84310a6a4bfc8748821103e28fc85b896d1512087c1308bd11e71011e05385e30c7e18e405380470436087c817888b0aea07e412c8b1913ca0362023c96d0eca42dc5448f6e803b00740138e8f004e3bcc01bc31d1b41007600e8911044e009c03c8f5c803b00740138eef0c9a23dc0238e8f1d8a043c769401d86be009c040853b003a05148508765216e2a247ae401d807200dc013801d242a1d9485b809b00e2029e326804680e3009c0384081807200dc013843101020c540a2811d214218e431f876b21a642243a9846f0a1a1b647868db3229d020601c8037004e10c400e921526021d9431c90b70102026e6d08f408103009c02380719b423d6201bc0270862013c6038107090a42242be853b0c7e03747f2401d99be3e9c23e8f92802f00d407e801d184a00dc0408ecd002e01541af80271de2323c219888b08de3c1c29d864108a6208440f883f216e262404580711dfd020601b801706be009c7788c8f00aa10cc04084410a7a19dc25080211d56495c0a8830b1d79020677f85351e0e10cc36f864108a620843ef8108806f005c01b803900aa0d7c013843307f215d40fc888b1852401423780810282284c8cb812d213a0544010908a810306147dc4037802e0d7c01c803707e600e402a8433013605048cb8151010211045318020810300e40a0812d206210cc90a8765216e26dc51f88210072050402a822d0866465c096909d1bce020426d815b25fe0fb40ac8ca3137a17a42f28149022606a447e409b8866026c7dc804f0cee041c242857d0101026e29d86df0c820c7c0c4813b022d020684e80851ff100de013901b045a1edc8454017806e3c0c0138ef10c9a1e1400b91651dfe00ac783403786be00dc47b803900aa009c8438ddd086615d44458c2908de3ed40a08a13232e4264038c151004100de01b835f00e2026c32680470101026e1f98055086625b43b2876b216e434c04581510136110429e887509422b0c53180170aca06b204dd22f0c9a1ebc023846f00ee05145c88fb91426427203bc9bd0056217a038c037205a087c6ee805508660d7c4b68765216e022c0a88021213201c484f4021888214f443a84a11586005c01088f1171901c601c853b086622cc02a896d0eca42dc04589b706ee1da46ed808500ee05647fa83d702920e7c0cc823d00e201bc0f289d50fde0e4404d8107031e03a47da409b960e230c0a087451f6a024c49a4037804e421c013901b1b5236ac1af864d0ea6301c03f8b0508fa11bc7d48f0d043600dc8228141242a066436c83030eda1dac85d80f301e21fac869823d06822e44873401d803a029c06b80390032009c02a8433033e367c6d19019211214ec1ff896d11661d943b490b7136e022c1bb809b2106021403b81591fca0f5c0a4839f033208f4038806f03ca27543f7839101f2041c0c780e91f4d03e658388c302821d147d380931261026e2198055004e006401c819f07fe25b43b290b7011605443b590d3211214ec15f864b2032111429e81190a7a14ec0138da31b4a367c02a835f073e026c07c8fe502763f443968a3716623e640a680971f4d03e61cf853d07f213b492b814904e2126c0c982630ae212e42e240e982822cc2038c96d0ed21d843b687a9007201c40d982db058222e407c82b11425035e053801d033e00641af80d70072009c02a843307fe06bc4b687b7010a056c3b68765203a36cc7f489bd0e9642dc0cc81490116490c0a882f70256049c20684f100363b7206bc53d088a067c01c8019004e0154219835f07fe25b43db864b07f2)))) (q (q (ReplayFast.packedGroup 6 0x31205cc64d005901de3fd8464806b172c7be87da803b00d400a800706be01dc00e80b9017637e429a84db1bf60e940138d711bea032c6fe40bb808a016473c853509b6040c74040b98112018e0138062811301640058215067101de5218df0803b001c00a803506be01dc044805906f200747084089830e022203bc02700ee02e40fb847f0176034c02c8df5134237f2069ce7f13420ce205dc0d908620164740863f017502e605c805900f237d205cc079067101de0058ded1bd202e427082931bfd004e29d8012806b005400383b5006a01dc062c64d017901de01a80070032005403b923b018a1dac72b8e7b21a62c2c7414077828a193403b40c5800e005491d8765018a3b5442f40c5a47628fc41084471a563852034c64d005a392a01ac007002a00d40348019018a009c10a8e6c818b11a421883e3004e085432681c901a901a600c8069001637f46e98df8817b01946ff4069804e002c031c2151be900d600c8015006a018c6f68e3913c238b4663827f1c75018e00a8035017201a46f88de91bf2243441e806280d3005405c8007003200d491d876500d2384c4868e7a80d300640b78d18806b006400a8007006a37b471c89e1247628fc0c58e3a806b001c1af8015018a0f8c01380d3006a37d47058e4f1c3e19340e480bd1c8100d600380d3002a0d7c0628019006a37f47098e571c4e02f40188e48806b005405c803500d237c201ac007002a48ec51f8821006a00c406dc4471c9500d6003923b147e208401a81ce81a700540038027003202746fa8e0b1c9e34ac73640c5818a03260058dec818b009c0628079001637c43c48dea818b002c6fa40b9827604f46f8409d86be01e622080c90b15009609d8ad2802f0bec11285ce802b001c1f5800b002a001c00b8027007e0fac1af80791d1e31bc6358eed1212009406240798b1a110c3258187074a032c1fb807514c6019c3dc818d0b8e20b495986b7104202e40ec4017804e005400c8007007e0fac32589a11d1e005c6378c6b086614f4779853b0c821b7c46080d3180604d45ef84771d8a15340f086f726ce3a8a00ac00707d6002c00a8c2500f2001c1af83711d2e3c0c04e8ecd06e23a5c0138ef106be03a431c80310059027602a80271de2323464783eb074a009477f8f070a764acc12f858b1d55005600383eb002a002c0138e8f0aae18fc7794015800e0fac0058079002a001a018c23303f208148b24015876a0d7c06e80151d2a19340328e98802b01541f583a5002a18fc78084db121203d440f401580aa10c401f83eb074a1144601923f026a00c45678821103e11d423b847105ca1b0c85b89fb15524a7400a837701b609142fe878b13aa02740d58c7e81bb0fac06e8c4b0b163a1497b8e9881bb0854220843107d60fdc531858b01ba18fc75f917d1d59037601f83eb247e00c423780ef10a101e6003807900b20dc401f83eb074a009c7788c6b18de3a3c31e8939180648fc410820b20ae1f7c5c54079800e01641b880dd00f23a5c32780e9991a32240d1803f07d603142284079800e01641b8803f01ba0fac1d285c90c7a24e4601923f1042207c411854d08de1f7c3b082bb08ee01e486880e880f318f42e4821b046201e465f85f481d30e948b280e909b6044c74384191d0903a675c84191d4d0376003805906e20fac06e8c89191a3a5c1238ecc81bb00fc1f583a50c8a172431e89391d12314c62b8c03247e208482b87df22f1035e35c838681ab37d4705809b1c8100d601a8892816b02d473f40378ba200da052c11b0ee5023650d808c812319340324035a18227ca00bc0271ddd004e218863f21d1001e01a8013002e001a044cdf11bda017c6fd4063961637fa015c6e50149004609d84e10021001e0158063004e37d470581b7086600647358089000e38c2031c027036e00ac00c8e6b1c16010c03180898c8239ba031c433003239ac98084531c3e2364410402b8086020403180270056382a040c0271cd9018e0218cbb004e382c0db8027084e018c6b28e1e80c748543b6874b0282009c45483e3226e39447204043804e37d201bc243157100ae4888e6a800f024422980070241005e01a8013002d00462e8822305f600445e5401786be00dc0158167002e018c73f402b86be00dc04081670056005c7098e7f008610cc61d853525fe4c04410881f1c4e28fc04491b31c72048c7244081806e067c6fe402b8102008400b802a8103059c72b402b82ce00aa00ec4331cf2007471b402b9bfa39fc0ae8e7a802f006470980a7003237f400b86390042006473d802b1d05005e00c8e57028a10cc00b8e39003a010a00bc0191cae051400b8043804239ea00bc0430272051c050846f002d00de1af8081004200dc05380d7194e037421893010c7a035206ec1811c49035e1f991af17a2057c29980d71c22058c70240d78862244405ace4701371744141409188a6208451f858713c243a2040c35f006e37a40538dfb0c7a02040108df8810310c497f881f00e342dc1219329056d00de01b809108fe10c403880b50c7a020471b8e1107ae007404d40818042331c04080dd1c0e38b40998e1a816b10c407480f9260202d429a81d501ad03e671281d51c3503a6218804300420376040885e81b337b4034c4e100d1024601b843100e2024431e81d51c364c0429a80d78042) (ReplayFast.packedGroup 6 0x192c2c680fb00ce044c08887b8819b00640ec405f8032017a050c6b90b363582017cc41005d01d621c819680bf00cc07080550072017c0a9814b0b962a943b6876511f6229409c814680bf016419c800a807f10e40664033807e01d42348019012a06840c7805f013a156405080330131028602f809d012200640d0809506be01d401f80a3088a041c0a6817303b220b403c864b01aa33cc1f3929280bf01d401f8469031e024400c81a10a7a041c026809900be10e44d080d4809b0d7c0a6839f020206d40c9816903a100fe04a83a5003200fc0ec8055031e00640d0841302bd00fe0af801900ea076400c81a101420264373803f074a0d7c026809d0ab208ac32580cb01aa0f9c91287bf0b8e1fec85b933702e20d4a026c4db087a00640d08107009a15f423785cb241a14dc0c640a1814200640d0835f020e0a0404e85cb019603541f387bf114a1fea00bc01700bd00ce37382fb006505d61d2910680eb006403a815302ea01d409e417583b205e40ba807500aa077c3b6876511f604e6214813906be26840a581dd08720e9c325853d088a172c1138f7d1e8a17dc26c84e10936128c2a681bf25be046418883e30d6e40020efc03b1549077636f814282f301d404a417580ea04f403a8147012a48540a0876b21a63da40a1416b874e065a03ac07502d6268419c800b034105ae03a818102c606840ba816e81f733c400580cb067101d603a80590259031e0b580c680eb016403a40e3a16e1d8c03b407580ea076423b8445134214f406a818d07ce1b7c89c87fb1002201c8698423091a495c0c781c9056501de8ee8afd231a235c93e407580b204b40af81d902f210f41d280e30c960e941f183e701aa110c2c68a6300ce01d43dc85c7105a1adc2dd854d21b601da071c4db084a44e2041c09100da28ec5ca809d01260bdc0cc82210e9101b60b2835f00d9000e26d8099034e03ec41e88470f2e1dbc04188810006038c086408d887a045c04692a881cf039c3b241db85f20262046c66f0ee500168b680bc800310fc1218ce5044e0014000808c83b303840c8402f84de00ba060c9a1018101c621f8070801f08a400741d785ae075a014c55f1abd007e014801e801f010400740678c96019a0ebc36d052d01b6276806d147507569858a8882ff18ec0bf41cf820a0d1c04c40e1830e01640ac4007800e03820d3c007034d04160038104839b001c13b41cb800e08420e4c007172d07160038b3c8387001c68241c1800e34020ddc0071b8d06e60039092836f001c61541b3800e341a0d7c0071b8102660038098835b001c63a41ab800e31ca0d4c0071df106960038c768343001c77b419f800e37120c8c0071bed063e0038eb6831b001c77d418b800e37220c4c0071971061e0038e72830b001c8104183800e41f20c0c007211905be003909482c7001c7d74161800e0fba0afc0071de90576003909082b7001c7384159800e39720a9c00720d1052e003905c828f001c8334143800e41b209fc0071e9904f60038f9c8273001c6bc4137800e3eb209ac0071f6104ce0038e20825b001c752412b800e3eca091c00720d50486003908e823b001c73a411b800e425a08cc0071fad045e0038f7a822b001c7924113800e3fb2087c0071fdd04360038fc08213001c7f54103800e3fc207ec0071c6503e60038fe081eb001c83f40e9800e41ea06ec0071f49036e0038e6681b3001c80a40d5800e3baa069c007210103260038e76818b001c80540bd800e407a05dc0071c8502d60038f88813b001c763409b800e408a04ac0071dc102460038c788113001c7894081800e3d8a034c0071ebd018e0038f348097001c7aa4045800e3832021c0071d2100ae0038f60804f001c7b2401d812a1f2a00ad1b30eda1d2c47d8765045a172c0cc81a524863df42fb82410055004e44585632279001e0098015000e00741da80270086012c00540278032020465d83b500c60f948798045100614ec31f8027260211a470f40638016010a025c0911005009e0138e311cde04fc736401d804e37d402c8e6a8027007400a800706be004c065804b074a01a46fe8dfb00c6172431e852101a501a602c80891c2205bc069853509b63ac47128107038a02d2025c3b50096018c062404b842a03741da821501aa05bc08381c50122026a009c015000e004c4d08019074a034c0258ded1bd237ec2e591cf00a63d22025c01901a6011402c8e111c6e075c0424013802a001c1d2801301920f8c034804b1bda37a41b88dfd1bf6138412185c9264218f4951404b80b2012c2198e1080d305bc069804b1bda37a46fe8dfb048618f454a404b80b238dc68c8e7e8027005400383a506be004c02580bd006239246f78e2b01b610c4090404b876a193403c806500d1004e00a800706be02ec1f1809d017a4c842c080131bfa38e4741932d0a760642009c3a50862004c6f68de91bfe138412185d10c7e187a009c04b0646380c70a813b002502de136852a813b0d7c00380150176012c04e83b5016d02ee05d80d881930e9400580c91bfa0aec6fd40bd876a02f206cc0d91bfa4cb409b8ad2817b193405e80dd876a19340328ca71cfa058471440d9801637ac97b8dfe816f19340328e151bfe38ec5b280b6817701e405d409b9c96026c74140d581223852069cdf900b239e205dc3b50016)) (q (ReplayFast.packedGroup 6 0xd04037850d21ce1cdc5d240358006048c23b80030246008c0dc92150ed21ffc004804107720f9c07a821500671934032811a8047010455280030046010401981210282019a019c0030046016400e83f900121d9485b91dd02a22bf421c83a70eda1d2c3b48055008214f4017810f044e172c041809b0fca01442ba81f90786046c20481b124ae18e42568b18805f025c3a2879703e5008e001876b21a6016400e801f02823da408d401f81ea04840cf8020803b00cc091401583aa00260048159002a23dc00a80bb00324c6408e40158016005498c80ba802b0024005818702b20fe43f2846f0192089c0bf400b80060472004c00b028211dc00a843f008248ec3b28769216e1e1c00e83c902c220443ca800914e900760a0923b0eca42dc00a91d101b500561da803302390026004805d017e2dc40614003806600640018015003a005c0b1401d8032000c0198015030e068401781410226025c678802103060e9c02a801d1f32061200ec0330032000c00a81a119e200840c1853d035e01440098b89242a1c0c07340158032000c0c0802f0032000c089818700aa05dc0d040038066000c00a8017890a14f4083834d009e14441fc80d71712133c251801c802b00bc01a8015013208bc01e87650f2e1db43a581a7002e00cc0018015005e00d40d3814f003e268404c822f007a1d9485b853d0032045c08680f90dce0a3c8ee81510dee030200fc9a107f2026429e844500320144445857507861044206895b00d6074c0df801303a21c0c29386f70dce12bc2568b3916122d1458a81bd00de032200ac033000614f400a804f090a028c083814d01d60d3428880d102e6027c14d882d003b121402781070a2214f41a680a3088a0fe46b28c2909ae10342b885a9037e1c0c0e34015806a089c01a8003007a007400a89a1003e01543b590d3073e138409d81cd0b9601d406c80dd01a6025c36f81b11f323f4439b8a4f11fa0d6c4c7401f817604cc3e080da803b000c4d08035002a073418a850f005e045c08680fd01f2050490a822d00aa12d43b6874b074e08b42e5819900ea3e6410b84df00390056019800300a214f422283f91342222c2ba83c3082210344ad806b03a606fc00981d10e06149c25784ad0b82163c0be829905a9000e01a802f006600fc00a81a70046000c0e5809901ca14cc0838485009e30a400f80d71ee9000e0118015006a02640178155013208bc5bf8002804700cc628803e802b00fc01a802f006603ac00a822700c2072c09d801f8046056c01c8107090a0fe43fc815d003e1b7c267853325a9018600a8157087a05ec01a4015806600fc5e88315006a00bc08481c30382043421e81cb1962005201fc035005e00fc030822d017a02d405d8e530219018601f8033006a02cc01e87650ed642dc869806100ee04dc954813280ef1ad405e80330f82059c0744061806a00bc084811702823da4081403f806a089c0178035006601dc445846f007a1dac01f90d300c101de09b808d0265018601a802f02821ad40e5850b0dbe057201fc88b08de042408b84db16fe499a01ed0e312da04ca01ac033061a00d4010853d088a00bc1fc864b06ae035494a803d009e12146b28c29020e2e2420684d703a6028201ec18f025a07242708439074e064401d80cc806b00cc1868167007e00bc01a84851116063c0af819101aa4a5404e92a9074e00f40524035825a063c0af8c3101a900be019802f088a14f40b284ed24ae031c070895f0a5a126c38180b307f2192c2b880350336400201ac0b30c9607d42b88ae4805f00cc1fc80330166059c00c8077030200d4019802f030a061c6ec8163242a1d9485b8d5104761dac869843d02820fc40a88183074e01843258019030205bc268809902923e6404990cf019501de01980b302ce00cc6ec8035005e073403b8055007e07341138aa50eda1d943b5874b216e434c0458151016203a406e80d302823da2058c5cb074e229405e808383323df439e84f9248501de0ad81330192136c0a086df13ad00be019805101663764325888b0aea07e42b190c309060f0c2df85c5227a32645c484090b1e1ae426284ad00ee15540fe91a90ca600bc184812501da0e4a017cc990c962e3c017935280ef05241cf8231060e0b1c1b14035806a14f42229257091a085428780331bb2042c0d281ab025a03540c892950076020c1f192ad101a1d8c3bd80768107085406a83a7088a13b40b2853d01c206446ec852d0e06495c24d80c70162020a060cb2b054a4c3c06f4083813a00640d0818d0dbe04b401d844509da05944af86010106088404c86f704720a3c5b7864b0ae2155480040b1888a059429e84ed0a5a1c0c4af8601002500d601a8033061a024406080d4806b00640d0815f006637640968191007602c41fc80348163063436f853709b6018421c83a70b96412c7be881d241a1dcc41e8afd1ed207fc058874c806b00cc0c686df0a6e136c21c83a70b96412c7be8035241a1dcc41e854d08de0d4c7b483bf078a0544098840d07f503ee36f8b9a81c313b40b64075874e01d2066c0970b96412c88c40cb8252049c20f8a1e80cf136c21e816a80bf1dec0ba403380be268403381470066017c033801903b200e402a835f0196021408c406780be268401980cd00aa00641d2805f088601641af81af0302) (q (ReplayFast.packedGroup 6 0x3c011401389b6002c1fc91af0ea600742378e59000d003e004864d076a0024006850f00ca001a006c0010021000e2708005001600e40554001802e007c0b284ed00f6000c1af80270a7a003403f800110e10036002835f00060084006805b074e002c00b801f08d200740a0816509da00e40048227264e1db43a58013010e003a009c00b002e007c234801d0282001401c8009264e1db447d853d02ca000c1af802700da006c04c86f71d36001c66a8915002a02b4009401780060014005803906be04ec2708017003a025c010800d074e016c1fc8f99001e44dc4458009000e11bc07d9326802f000c270800b0276001401c835f0042005c603800d002a00241d38437032d000e005835f0046016400480290ba200ac00f800317e210dc03c800c8007002c0118059001200ac00f813b074a0014001801d012e00941f3800d006245940078053043e01ca015c005042a0b24006401b8aea01448ac4001888a00540058441001a0d7c944841708120fe43a988f70ada1934053848307863c3404c8001226a006c14282490d9a4d4c00f402980320052000c00101fd009e00081888047000409f401f8002045200ec00101110056000808080230004034400f8002018a006c0010095002e00080428013000401540078002009a002c0010089000e000808908ee04fa000c009000200140af800302ae10fc0038777109a00cc0c64007802a45c2001c001031e00140af800900060274003823b001606840078095111611bc0c6898919960032007c0090b9208ec000800502be136c21f83a50fae21f40c6800d8b92003a005c001000a06b405c40078012001c12180010342002c0c8805526360022005c0090b920004002815f0ef221f40c68243001d001e0ce81f9046619346e882f4800700040c781a3000200140af84db001210fc00182430ba2066400580990292003410d8221000e06841cf80af031a1bec008803710ee21e486587d9109a08644ef8a0300660bdc02b815104ca2382008c091035a18e45828064801b1744121843f152200340084007850e066400485d104860004002815f09b610fc001821b073e0d9405780070db20bdc0c682190df614dc3de874b21a621343eb8505132e00cc52a868903ad00560008055032100462e88243087e445a005c00905da1d2c3bc8243000200140af84db087e4ca40674009800600040d4400580020014004818f08d204b410a80d5009206ac0d2850f03220f9c89c87fb01c62012004c0010322001402a8003000206a421f83a5048617448f7910c800b00140048001035a008406a83a70016000c0d485c9087e004404e8015031e13843ea883d111611bc242818d039243ba00ac001012214f40b2806d013201440018001035210fc1fc85750786063412182251d3618ec31486f905d1004600081ad0042035400181a91296002e0018001035200040d0842707f215b41e1801b000223dc04e81ad00420354603812d012201fc00884ed02ca28ec0978099020a0bdc1478b050c9a086c00586030f7a1b6407b4011874e000402a818f11ee0274603812d014e076a005c00104660bb404e400980020642002c095000300140048011002a045c09980010016085406e916d059202d447b813c802b002400880150265004600f801d01fa06dc005843f000a004404c814d073e14f40838193009a05443f180ba803f005400284690366041c29e800b087e090c8b6866b021a088c0268098802b00e400a800a803b11a40024001801600740008186803b007400f80390016001423480150225007e00e800902c50076000800b80160074001811d03e2067c0dd8009026a0014234810f004601e407a400b800a000c0048135023a00e40f881bb0a1e007c2348439021e13842c3813b147e002c1f191af00ea06e2005c03900aa00243af8773183100160148005005e002c016916d021900a601a8005005e00e4004802916ca045a014c035000a00bc0058029090a4cac93681a6805300e45b28029023100d60028109005b00bc01c800b002b45a42c34005805e002c00a802d03460012016c009002a04dc016809904a202f2016c02f0072002c0a2916900f900560178039001600b404c8145002a01f2016c02f00aa002c004835f006a1bec01e82430ba245b40008621016a058c31c802c807b002c01782511bb245b401480c4806b00240958dd90052050a019c4db1a2900be004813302b6002c019815701fa37640ac83231a5600bc05d40338002061c2e88243001204cc21f808f0fc61dec05d87f502ea0562014c43f0ba2017c544400b8016000c0918033005100be1288098805301640dc40238072161c3b487610eca42dc0048439052a138c978400b8016000c01c8055004602140904023821e00246ec8134802b01c43b2400f8c762ae2004c0150006002402a8041004606e490a87650ed242dc3cb87870ffe003c0a0810f1ca6025c08f812102a214f40178123074a1cf40ca819f227211dc1f183e7017e03d407784410052128405b402f8012000c007810f1ca648543b290b70ed20154020801f074e00bc57e400f8006008c0dc92150ed6434c3b487870eda1fac3d4818b033e06ec0f88009015200d43a9807f11ee0fe42378483013607140cc8141217608f4053864d01320ab40e78f0d051e003c07880f30db2) (ReplayFast.packedGroup 2 0x7000a007c00080110a6e003400c80090dbe000a002c00f004600146ec801c800b0004008853709b6003400c80090dbe001401d89db0015003e006801900120164005400d800a0054005800d00b2003c01190a10282051409d801d0132011c00f400f80161db447d8b7b000d003600680090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37135 : (runProg 6 (evenMask 217) (s37135,get4 s37135 0) p37135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h52 h72 h80 h85 h88 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7517,(R u1 Z3 1)⟩,⟨(R u21 Z1044 21),Z4464,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1882 37),(R (R Z5960 u68 68) u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2799,(R (R Z6731 u68 68) u71 71),Z2799,Z2799⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3829,(R (R Z7775 u104 104) u128 128),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4598,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2152,(R Z6089 u70 70),Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R (R Z6882 u68 68) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4152,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u21 Z1467 21),Z4730,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u46 Z2345 46),(R Z6261 u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3236,(R (R Z7030 u70 70) u128 128),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z813 80),Z4314,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1591 91),Z5466,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6560,Z2594,Z2594⟩,⟨Z3405,Z7186,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7543 u104 104),(R u65 Z24 65)⟩,⟨(R u21 Z1102 21),Z4508,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1902 101),(R Z5993 u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,(R (R Z6756 u68 68) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,Z4634,Z1351,Z1351⟩,⟨(R u108 Z2201 108),(R Z6106 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6907 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4194,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1506,Z5098,Z1506,Z1506⟩,⟨Z2414,Z6364,Z2414,Z2414⟩,⟨Z3273,(R Z7058 u71 71),Z3273,Z3273⟩⟩,⟨⟨(R u65 Z866 65),Z4346,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5601,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u116 Z2679 116),Z6590,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3449,Z7255,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,Z7700,(R u1 Z40 1)⟩,⟨(R u21 Z1162 21),Z4536,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1995 101),(R (R Z6027 u68 68) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2873,(R Z6797 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z482,Z4078,Z482,Z482⟩,⟨(R u27 Z1377 27),Z4664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),(R Z6158 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),(R Z6948 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4244,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1526,Z5174,Z1526,Z1526⟩,⟨(R u57 Z2490 57),(R Z6399 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3319,(R Z7119 u71 71),Z3319,Z3319⟩⟩,⟨⟨Z924,Z4388,Z924,Z924⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u116 Z2697 116),(R Z6620 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3525,(R Z7312 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3787,Z7738,(R u1 Z101 1)⟩,⟨(R u88 Z1238 88),Z4564,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u57 Z2080 57),(R Z6060 u70 70),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2932 121),(R Z6845 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4114,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1400 27),Z4696,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6201 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3173,(R (R Z6993 u70 70) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z751 80),Z4280,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1549,Z5399,Z1549,Z1549⟩,⟨(R u116 Z2570 116),Z6523,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3353,(R (R Z7149 u71 71) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z989,Z4422,Z989,Z989⟩,⟨Z1817,Z5849,Z1817,Z1817⟩,⟨Z2753,(R Z6707 u128 128),Z2753,Z2753⟩,⟨Z3593,(R Z7362 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7522,(R u1 Z9 1)⟩,⟨(R u21 Z1051 21),Z4472,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1889 101),(R Z5965 u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,(R (R Z6738 u68 68) u71 71),Z2803,Z2803⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3835,(R Z7795 u128 128),(R (R Z321 u5 5) u8 8)⟩,⟨Z1318,Z4606,Z1318,Z1318⟩,⟨Z2163,(R Z6093 u70 70),Z2163,Z2163⟩,⟨(R u57 Z2956 57),(R (R Z6887 u70 70) u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4166,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1489,Z4919,Z1489,Z1489⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6274,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3258 u128 128),(R Z7037 u71 71),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4322,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1598 91),Z5481,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2621 116),Z6564,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3417,(R Z7207 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7559,(R u65 Z28 65)⟩,⟨Z1112,Z4515,Z1112,Z1112⟩,⟨(R (R (R Z1957 u70 70) u104 104) u110 110),(R (R Z5999 u68 68) u104 104),(R (R (R Z1957 u70 70) u104 104) u110 110),(R (R (R Z1957 u70 70) u104 104) u110 110)⟩,⟨Z2843,(R (R Z6763 u68 68) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1356,Z4642,Z1356,Z1356⟩,⟨(R u108 Z2250 108),(R Z6126 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6914 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4210,Z666,Z666⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨Z2430,(R Z6370 u104 104),Z2430,Z2430⟩,⟨Z3277,(R Z7065 u71 71),Z3277,Z3277⟩⟩,⟨⟨Z892,Z4358,Z892,Z892⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5636,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2684 116),Z6595,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3495,Z7263,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R Z7707 u104 104),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),Z4542,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2019,(R (R Z6031 u70 70) u71 71),Z2019,Z2019⟩,⟨(R u88 Z2889 88),(R Z6804 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,⟨(R u91 Z1383 91),Z4672,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2267 108),(R (R Z6166 u71 71) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3136 121),(R Z6954 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4252,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1533,Z5187,Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z6496,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3325,(R (R Z7127 u71 71) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z931,Z4398,Z931,Z931⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R u37 Z2703 37),(R Z6624 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,Z7343,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R Z7745 u104 104),(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),Z4574,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u121 Z2096 121),(R Z6064 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R Z6851 u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4124,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z4706,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z6221,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,(R (R Z7000 u70 70) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z760 80),Z4290,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1554 27),Z5431,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,(R Z6529 u128 128),Z2577,Z2577⟩,⟨Z3375,(R Z7165 u71 71),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4430,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1825,(R Z5874 u68 68),Z1825,Z1825⟩,⟨Z2764,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2764,Z2764⟩,⟨Z3602,(R Z7369 u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3660,Z7529,(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4488,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1893 101),(R Z5974 u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2807,(R (R Z6745 u68 68) u71 71),Z2807,Z2807⟩⟩,⟨⟨(R Z326 u5 5),Z3841,(R (R Z7811 u104 104) u128 128),(R Z326 u5 5)⟩,⟨Z1327,Z4614,Z1327,Z1327⟩,⟨Z2188,(R (R Z6097 u70 70) u128 128),Z2188,Z2188⟩,⟨(R u121 Z2976 121),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z622,Z4178,Z622,Z622⟩,⟨(R Z1498 u85 85),Z4995,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2383,Z6288,Z2383,Z2383⟩,⟨Z3265,(R Z7044 u71 71),Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4328,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5491,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u116 Z2630 116),(R Z6568 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3436,Z7238,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7566 u128 128),(R u65 Z32 65)⟩,⟨(R u88 Z1132 88),Z4522,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1961 37),(R Z6018 u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2855,(R Z6770 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z466,Z3951,Z466,Z466⟩,⟨(R u27 Z1365 27),Z4650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),(R Z6135 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3074 u52 52),(R Z6921 u70 70),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z671,Z4222,Z671,Z671⟩,⟨Z1514,Z5141,Z1514,Z1514⟩,⟨Z2434,Z6384,Z2434,Z2434⟩,⟨Z3281,(R Z7085 u71 71),Z3281,Z3281⟩⟩,⟨⟨Z901,Z4366,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5656,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2688 116),(R Z6599 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3512,(R Z7270 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7724,(R u65 Z71 65)⟩,⟨(R u88 Z1228 88),Z4548,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6040 u70 70),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z6831 u68 68) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z508,Z4096,Z508,Z508⟩,⟨(R u91 Z1389 91),Z4680,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2272 108),Z6180,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3143 121),(R Z6982 u70 70),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z724,Z4262,Z724,Z724⟩,⟨Z1541,Z5191,Z1541,Z1541⟩,⟨Z2548,(R Z6503 u104 104),Z2548,Z2548⟩,⟨Z3333,(R Z7135 u71 71),Z3333,Z3333⟩⟩,⟨⟨Z935,Z4407,Z935,Z935⟩,⟨Z1786,Z5772,Z1786,Z1786⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6628 u104 104) u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3569,Z7351,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3816,Z7761,(R Z162 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4582,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u46 Z2122 46),(R Z6068 u70 70),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2944 121),(R (R Z6858 u68 68) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,⟨(R u91 Z1424 91),Z4714,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z6225,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7007 u70 70),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u80 Z804 80),Z4299,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u27 Z1564 27),Z5443,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2581 116),Z6534,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3382,(R (R Z7172 u71 71) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u88 Z1016 88),Z4444,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5899,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2774 u38 38),(R (R Z6720 u68 68) u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,(R (R Z7376 u104 104) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7536,(R u65 Z20 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4500,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1897 101),(R Z5987 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2819,(R Z6750 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z415 1),Z3860,Z7846,(R u1 Z415 1)⟩,⟨Z1344,Z4622,Z1344,Z1344⟩,⟨(R Z2195 u44 44),(R Z6101 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z6900 u70 70) u71 71) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4186,Z634,Z634⟩,⟨Z1502,Z5090,Z1502,Z1502⟩,⟨Z2395,Z6359,Z2395,Z2395⟩,⟨Z3269,(R Z7051 u71 71),Z3269,Z3269⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4336,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u80 Z1635 80),Z5505,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2674 116),(R Z6572 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3443,(R Z7247 u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7694,(R u1 Z36 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4528,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1971 37),(R Z6022 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2859,(R Z6777 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,⟨(R u27 Z1369 27),Z4658,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2259 108),(R (R Z6140 u71 71) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6927 u70 70),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z679,Z4230,Z679,Z679⟩,⟨Z1519,Z5155,Z1519,Z1519⟩,⟨Z2443,Z6393,Z2443,Z2443⟩,⟨Z3285,(R Z7092 u71 71),Z3285,Z3285⟩⟩,⟨⟨Z908,Z4378,Z908,Z908⟩,⟨(R Z1734 u38 38),Z5710,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2693 116),(R Z6611 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3519,(R Z7292 u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R Z7731 u128 128),(R u1 Z91 1)⟩,⟨(R u88 Z1234 88),Z4556,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u57 Z2067 57),(R Z6048 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2927 57),(R (R Z6838 u68 68) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4106,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1396 27),Z4688,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z6194,Z2276,Z2276⟩,⟨Z3158,(R Z6989 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z742,Z4272,Z742,Z742⟩,⟨Z1545,Z5221,Z1545,Z1545⟩,⟨Z2560,Z6515,Z2560,Z2560⟩,⟨Z3341,(R Z7142 u71 71),Z3341,Z3341⟩⟩,⟨⟨(R u27 Z954 27),Z4414,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z5813,Z1791,Z1791⟩,⟨(R u101 Z2732 101),Z6702,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3577,Z7357,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3822,(R Z7768 u128 128),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4590,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2136 46),(R (R Z6072 u70 70) u104 104),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z2948 57),(R Z6875 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4144,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u21 Z1449 21),Z4722,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u46 Z2335 46),Z6238,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3211,(R (R Z7014 u70 70) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z809 80),Z4306,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1580 91),Z5452,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R Z6540 u104 104),Z2585,Z2585⟩,⟨Z3388,Z7179,Z3388,Z3388⟩⟩,⟨⟨(R u116 (R u88 Z1028 88) 116),Z4456,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5954 u68 68) u70 70),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2779 u38 38),(R (R Z6726 u68 68) u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3620,(R Z7397 u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z7519,(R u1 Z5 1)⟩,⟨(R u21 Z1046 21),Z4467,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1883 37),(R Z5961 u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,(R (R Z6732 u68 68) u71 71),Z2800,Z2800⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3830,Z7788,(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4600,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),(R Z6090 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2953 57),(R (R Z6883 u68 68) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4156,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1470,Z4732,Z1470,Z1470⟩,⟨(R u46 Z2348 46),(R Z6262 u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨Z3251,(R Z7034 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4316,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1592 91),Z5469,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z6561,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3408,(R Z7187 u128 128),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7544 u104 104),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),Z4510,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1903 101),(R Z5994 u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2837,(R Z6759 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z4636,Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z6113 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6908 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4196,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1507,Z5100,Z1507,Z1507⟩,⟨Z2418,Z6366,Z2418,Z2418⟩,⟨Z3274,(R Z7059 u71 71),Z3274,Z3274⟩⟩,⟨⟨Z883,Z4348,Z883,Z883⟩,⟨Z1659,Z5610,Z1659,Z1659⟩,⟨(R u116 Z2681 116),Z6591,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3463,(R Z7256 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,Z7702,(R u1 Z41 1)⟩,⟨(R u21 Z1164 21),Z4538,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1996 101),(R (R Z6028 u68 68) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6798 u68 68) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,⟨(R u91 Z1378 91),Z4666,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),(R Z6161 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3123 57),(R Z6949 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u46 Z690 46),Z4246,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1527,Z5175,Z1527,Z1527⟩,⟨(R u57 Z2493 57),Z6493,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3320,(R (R Z7120 u71 71) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z927,Z4390,Z927,Z927⟩,⟨Z1761,Z5737,Z1761,Z1761⟩,⟨(R u116 Z2698 116),(R Z6621 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3539,Z7317,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3789,Z7739,(R u1 Z104 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4566,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u57 Z2083 57),(R Z6061 u70 70),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2933 121),(R Z6846 u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4116,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1401 27),Z4700,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),(R Z6202 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u46 Z3174 46),(R Z6996 u70 70),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u80 Z753 80),Z4284,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1550,Z5402,Z1550,Z1550⟩,⟨(R u116 Z2571 116),Z6524,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3359,(R (R Z7150 u71 71) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z992,Z4424,Z992,Z992⟩,⟨Z1818,Z5850,Z1818,Z1818⟩,⟨Z2754,(R Z6709 u128 128),Z2754,Z2754⟩,⟨Z3595,Z7365,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R Z7523 u104 104),(R u1 Z10 1)⟩,⟨(R u21 Z1053 21),Z4476,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1890 101),(R Z5966 u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,(R (R Z6739 u68 68) u71 71),Z2804,Z2804⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3837,(R Z7796 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨Z1319,Z4608,Z1319,Z1319⟩,⟨(R Z2168 u110 110),(R Z6094 u70 70),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2973 121),(R (R Z6890 u70 70) u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R Z1494 u85 85),Z4956,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6282,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3259 u128 128),(R Z7039 u71 71),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4324,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1603,Z5484,Z1603,Z1603⟩,⟨(R u116 Z2623 116),(R Z6565 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3432,Z7210,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z7560 u128 128),(R u65 Z29 65)⟩,⟨Z1113,Z4516,Z1113,Z1113⟩,⟨Z1958,(R (R Z6000 u68 68) u104 104),Z1958,Z1958⟩,⟨Z2850,(R Z6765 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,⟨Z1357,Z4644,Z1357,Z1357⟩,⟨(R u108 Z2251 108),(R Z6127 u71 71),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6915 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4212,Z668,Z668⟩,⟨Z1511,Z5125,Z1511,Z1511⟩,⟨Z2431,(R Z6371 u104 104),Z2431,Z2431⟩,⟨Z3278,(R Z7066 u71 71),Z3278,Z3278⟩⟩,⟨⟨Z894,Z4360,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5637,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2685 116),Z6596,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3508,(R Z7264 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R Z7709 u104 104),(R u1 Z45 1)⟩,⟨(R u88 Z1181 88),Z4544,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2028,(R (R Z6032 u70 70) u71 71),Z2028,Z2028⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z6805 u68 68) u128 128),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z504,Z4086,Z504,Z504⟩,⟨(R u91 Z1384 91),Z4674,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),(R (R Z6167 u71 71) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3137 121),(R Z6956 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z703,Z4254,Z703,Z703⟩,⟨Z1534,Z5188,Z1534,Z1534⟩,⟨Z2537,Z6498,Z2537,Z2537⟩,⟨Z3326,(R Z7128 u71 71),Z3326,Z3326⟩⟩,⟨⟨Z932,Z4400,Z932,Z932⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6625 u104 104) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3564,Z7344,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3811,(R Z7746 u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4576,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u121 Z2106 121),(R Z6065 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R Z6853 u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4128,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z4708,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z6222,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,(R (R Z7001 u70 70) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z763,Z4292,Z763,Z763⟩,⟨(R u27 Z1558 27),Z5432,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2578 116),(R Z6530 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3376,(R (R Z7166 u71 71) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z1013 u52 52),Z4432,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1831,(R Z5875 u68 68),Z1831,Z1831⟩,⟨Z2766,(R (R Z6714 u68 68) u70 70),Z2766,Z2766⟩,⟨Z3603,(R Z7372 u104 104),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7530 u128 128),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4490,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1894 101),(R Z5976 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2810,(R (R Z6746 u68 68) u71 71),Z2810,Z2810⟩⟩,⟨⟨Z406,Z3854,(R Z7815 u104 104),Z406⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨(R Z2191 u44 44),(R (R Z6098 u70 70) u128 128),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z6896 u70 70) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z628,Z4180,Z628,Z628⟩,⟨(R Z1499 u85 85),Z5053,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2388,(R Z6290 u128 128),Z2388,Z2388⟩,⟨Z3266,(R (R Z7045 u71 71) u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u80 Z826 80),Z4330,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1628 u24 24),Z5492,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2632,(R Z6569 u104 104),Z2632,Z2632⟩,⟨Z3437,Z7239,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,Z7688,(R u65 Z33 65)⟩,⟨(R u88 Z1134 88),Z4524,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1962 37),(R Z6019 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2856,(R (R Z6771 u68 68) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z469,Z3959,Z469,Z469⟩,⟨(R u27 Z1366 27),Z4652,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2255 108),(R (R Z6137 u71 71) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6922 u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z676,Z4224,Z676,Z676⟩,⟨Z1515,Z5144,Z1515,Z1515⟩,⟨Z2435,Z6389,Z2435,Z2435⟩,⟨Z3282,(R Z7086 u71 71),Z3282,Z3282⟩⟩,⟨⟨Z904,Z4367,Z904,Z904⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5691,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2690 116),(R Z6600 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3514,(R (R Z7271 u104 104) u128 128),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z7725,Z88⟩,⟨(R u88 Z1229 88),Z4550,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6045 u70 70),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2918 57),(R Z6834 u68 68),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z509,Z4098,Z509,Z509⟩,⟨(R u91 Z1390 91),Z4682,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2273 108),Z6189,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3144 121),(R Z6983 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z735,Z4264,Z735,Z735⟩,⟨Z1542,Z5192,Z1542,Z1542⟩,⟨Z2551,(R Z6504 u104 104),Z2551,Z2551⟩,⟨Z3335,(R (R Z7136 u71 71) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z936,Z4408,Z936,Z936⟩,⟨Z1787,Z5773,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6678,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3572,(R Z7352 u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3817,(R Z7762 u128 128),(R Z163 u8 8)⟩,⟨(R u88 Z1249 88),Z4584,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u46 Z2124 46),(R (R Z6069 u70 70) u104 104),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2945 121),(R (R Z6860 u68 68) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,⟨(R u91 Z1427 91),Z4716,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2330 46),Z6226,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7008 u70 70) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4300,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1565 27),Z5444,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2582 116),Z6535,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3384,Z7174,Z3384,Z3384⟩⟩,⟨⟨(R u116 Z1019 116),Z4446,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1846 108),(R Z5923 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2776 u38 38),(R (R Z6721 u68 68) u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,Z7390,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7537,(R u65 Z21 65)⟩,⟨Z1095,Z4502,Z1095,Z1095⟩,⟨(R u101 Z1898 101),(R Z5990 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R Z6753 u68 68),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R Z7847 u128 128),(R u1 Z417 1)⟩,⟨Z1345,Z4624,Z1345,Z1345⟩,⟨(R u108 Z2197 108),(R Z6102 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),(R Z6901 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z637,Z4188,Z637,Z637⟩,⟨Z1503,Z5091,Z1503,Z1503⟩,⟨Z2401,Z6361,Z2401,Z2401⟩,⟨Z3270,(R (R Z7052 u71 71) u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4342,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5507,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u116 Z2675 116),Z6583,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3445,Z7248,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,Z7695,(R u1 Z37 1)⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6024 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,(R (R Z6778 u68 68) u128 128),Z2861,Z2861⟩⟩,⟨⟨Z478,Z4064,Z478,Z478⟩,⟨(R u27 Z1374 27),Z4659,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2260 108),(R Z6149 u71 71),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,(R Z6929 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u46 Z680 46),Z4232,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1522,Z5156,Z1522,Z1522⟩,⟨(R u46 Z2449 46),Z6394,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3288,(R Z7093 u71 71),Z3288,Z3288⟩⟩,⟨⟨Z909,Z4380,Z909,Z909⟩,⟨(R Z1735 u38 38),Z5713,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2694 116),(R Z6617 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3521,Z7309,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R Z7732 u128 128),(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4558,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u57 Z2070 57),(R Z6057 u70 70),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2928 57),(R Z6839 u68 68),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4108,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),Z4690,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6195,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u46 Z3166 46),(R Z6990 u70 70),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z744,Z4274,Z744,Z744⟩,⟨Z1546,Z5309,Z1546,Z1546⟩,⟨(R Z2562 u52 52),Z6516,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3347,(R Z7143 u71 71),Z3347,Z3347⟩⟩,⟨⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,Z5829,Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z6703,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3578,Z7359,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R Z7771 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4592,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2141 u44 44),(R Z6081 u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6876 u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4146,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1455 21),Z4724,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 Z2336 46),Z6250,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3219,(R (R (R Z7015 u70 70) u104 104) u128 128),Z3219,Z3219⟩⟩,⟨⟨(R u80 Z810 80),Z4308,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1584 91),Z5454,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,Z6550,Z2586,Z2586⟩,⟨Z3390,(R Z7180 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u116 Z1030 116),Z4458,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1878 37),(R (R Z5956 u68 68) u70 70),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2790,(R (R Z6728 u68 68) u70 70),Z2790,Z2790⟩,⟨Z3632,Z7512,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7520,(R u1 Z6 1)⟩,⟨(R u21 Z1047 21),Z4468,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1885 37),(R Z5962 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R (R Z6734 u68 68) u71 71),Z2801,Z2801⟩⟩,⟨⟨Z317,Z3832,(R Z7790 u128 128),Z317⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4602,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2158 108),(R Z6091 u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2954 57),(R (R Z6884 u70 70) u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4162,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1476,Z4906,Z1476,Z1476⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6263 u104 104),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3252,(R (R Z7035 u70 70) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u80 Z816 80),Z4318,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1596 91),Z5472,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),Z6562,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R (R Z7545 u104 104) u128 128),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),Z4512,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1904 101),(R (R Z5997 u68 68) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2839,(R Z6761 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1354,Z4638,Z1354,Z1354⟩,⟨(R u108 Z2205 108),(R Z6114 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6909 u70 70) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4202,Z647,Z647⟩,⟨Z1508,Z5101,Z1508,Z1508⟩,⟨Z2427,Z6368,Z2427,Z2427⟩,⟨Z3275,(R (R Z7060 u71 71) u104 104),Z3275,Z3275⟩⟩,⟨⟨Z885,Z4354,Z885,Z885⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5613,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2682 116),Z6592,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3465,(R Z7257 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,Z7703,(R u1 Z42 1)⟩,⟨Z1167,Z4539,Z1167,Z1167⟩,⟨(R u101 Z1998 101),(R (R Z6029 u70 70) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6801 u68 68),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z485,Z4080,Z485,Z485⟩,⟨(R u91 Z1379 91),Z4668,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R Z6162 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3124 57),(R Z6950 u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4248,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1530,Z5176,Z1530,Z1530⟩,⟨(R u57 Z2499 57),Z6494,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3321,(R Z7123 u71 71),Z3321,Z3321⟩⟩,⟨⟨Z929,Z4394,Z929,Z929⟩,⟨Z1762,Z5747,Z1762,Z1762⟩,⟨(R u116 Z2699 116),(R Z6622 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3540,Z7318,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z113,Z3791,(R Z7740 u128 128),Z113⟩,⟨(R u88 Z1240 88),Z4568,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2086,(R Z6062 u70 70),Z2086,Z2086⟩,⟨(R u121 Z2934 121),(R (R Z6847 u68 68) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4118,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),Z4702,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R Z6203 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3175 46),(R Z6998 u70 70),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u80 Z754 80),Z4286,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1552,Z5412,Z1552,Z1552⟩,⟨Z2573,Z6525,Z2573,Z2573⟩,⟨Z3372,(R (R (R Z7151 u71 71) u104 104) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z1003,Z4426,Z1003,Z1003⟩,⟨Z1819,Z5851,Z1819,Z1819⟩,⟨Z2755,(R Z6710 u128 128),Z2755,Z2755⟩,⟨Z3596,Z7367,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7526,(R u1 Z11 1)⟩,⟨(R u21 Z1055 21),Z4480,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1891 101),(R Z5968 u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3839,(R Z7809 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨Z1321,Z4610,Z1321,Z1321⟩,⟨Z2170,(R Z6095 u70 70),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R (R Z6891 u70 70) u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z619,Z4174,Z619,Z619⟩,⟨(R Z1495 u85 85),Z4965,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6285,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3260 u128 128),(R Z7042 u71 71),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4326,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨(R u116 Z2626 116),(R Z6566 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3433,Z7212,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7564,(R u65 Z30 65)⟩,⟨Z1114,Z4518,Z1114,Z1114⟩,⟨(R u37 Z1959 37),(R Z6009 u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2853,(R Z6768 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,⟨Z1358,Z4646,Z1358,Z1358⟩,⟨(R u108 Z2252 108),(R Z6130 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6916 u70 70) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4218,Z669,Z669⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨Z2432,(R Z6372 u104 104),Z2432,Z2432⟩,⟨Z3279,(R (R Z7067 u71 71) u128 128),Z3279,Z3279⟩⟩,⟨⟨Z896,Z4362,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5648,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2686 116),(R Z6597 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3509,(R Z7267 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R Z7710 u104 104),(R u65 Z69 65)⟩,⟨(R u88 Z1183 88),Z4546,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2032 u38 38),(R Z6034 u70 70),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6829 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,⟨(R u91 Z1385 91),Z4676,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2269 108),Z6170,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3138 121),(R Z6957 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4256,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1535,Z5189,Z1535,Z1535⟩,⟨Z2541,(R Z6501 u104 104),Z2541,Z2541⟩,⟨Z3327,(R (R Z7129 u71 71) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z933,Z4402,Z933,Z933⟩,⟨Z1773,Z5752,Z1773,Z1773⟩,⟨(R u37 Z2712 37),(R (R Z6626 u104 104) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3566,(R Z7345 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z156,Z3813,(R (R Z7747 u104 104) u128 128),Z156⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4578,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2112,(R Z6066 u70 70),Z2112,Z2112⟩,⟨(R u121 Z2941 121),(R Z6854 u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4130,Z560,Z560⟩,⟨(R u91 Z1422 91),Z4710,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z6223,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7004 u70 70),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z766,Z4294,Z766,Z766⟩,⟨(R u27 Z1559 27),Z5436,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2579 116),(R Z6531 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3378,(R Z7170 u71 71),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4436,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5879 u70 70),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2768,(R (R Z6715 u68 68) u70 70),Z2768,Z2768⟩,⟨Z3613,(R Z7374 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R Z7531 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4492,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1895 101),(R Z5985 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2811,(R (R (R Z6747 u68 68) u71 71) u128 128),Z2811,Z2811⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R (R Z7816 u104 104) u128 128),(R u1 Z408 1)⟩,⟨Z1330,Z4618,Z1330,Z1330⟩,⟨(R Z2193 u44 44),(R (R Z6099 u70 70) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2978 121),(R (R Z6898 u70 70) u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z630,Z4182,Z630,Z630⟩,⟨Z1500,Z5086,Z1500,Z1500⟩,⟨Z2389,(R Z6291 u128 128),Z2389,Z2389⟩,⟨Z3267,(R Z7048 u71 71),Z3267,Z3267⟩⟩,⟨⟨Z830,Z4332,Z830,Z830⟩,⟨(R Z1629 u16 16),Z5493,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2639,(R Z6570 u104 104),Z2639,Z2639⟩,⟨Z3439,(R Z7240 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7689 u104 104),(R u65 Z34 65)⟩,⟨(R u88 Z1136 88),Z4526,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1969 37),(R Z6020 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2857,(R Z6774 u68 68),Z2857,Z2857⟩⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,⟨(R u27 Z1367 27),Z4654,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2256 108),(R (R Z6138 u71 71) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6923 u70 70),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z677,Z4226,Z677,Z677⟩,⟨Z1516,Z5145,Z1516,Z1516⟩,⟨(R u46 Z2437 46),Z6390,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3283,(R (R Z7087 u71 71) u104 104),Z3283,Z3283⟩⟩,⟨⟨Z905,Z4368,Z905,Z905⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨(R u116 Z2691 116),(R Z6609 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3515,Z7290,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R Z7726 u128 128),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4551,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6046 u70 70),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2920 57),(R Z6836 u68 68),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,⟨(R u91 Z1393 91),Z4684,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6191,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3150 121),(R (R Z6984 u70 70) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z738,Z4266,Z738,Z738⟩,⟨Z1543,Z5214,Z1543,Z1543⟩,⟨Z2558,Z6513,Z2558,Z2558⟩,⟨Z3337,(R (R Z7137 u71 71) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u27 Z941 27),Z4410,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z5783,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6682,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3574,Z7353,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3818,Z7766,(R Z164 u8 8)⟩,⟨Z1254,Z4586,Z1254,Z1254⟩,⟨(R u46 Z2134 46),(R (R Z6070 u70 70) u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨Z2946,(R (R Z6861 u68 68) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),Z4140,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1446,Z4718,Z1446,Z1446⟩,⟨(R u46 Z2332 46),(R Z6230 u128 128),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R Z3209 u110 110),(R (R Z7011 u70 70) u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z807 80),Z4302,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u27 Z1566 27),Z5445,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2583 116),Z6536,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),Z4448,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u116 Z1847 116),Z5946,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2777 u38 38),(R (R Z6722 u68 68) u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3617,Z7395,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7538 u128 128),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z4504,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1899 101),(R Z5991 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R Z6754 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z429,Z3862,(R Z7848 u128 128),Z429⟩,⟨Z1347,Z4626,Z1347,Z1347⟩,⟨(R u108 Z2198 108),(R Z6103 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2982 121),(R Z6903 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4190,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,Z5092,Z1504,Z1504⟩,⟨Z2403,Z6362,Z2403,Z2403⟩,⟨Z3271,(R Z7054 u71 71),Z3271,Z3271⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4343,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u80 Z1644 80),Z5587,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2677 116),Z6584,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3446,(R Z7249 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R Z7696 u128 128),(R u1 Z38 1)⟩,⟨(R u21 Z1160 21),Z4532,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1973 37),(R (R Z6025 u68 68) u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2862,(R Z6795 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,⟨(R u27 Z1375 27),Z4660,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2261 108),(R Z6150 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3111 57),(R Z6930 u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4238,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1524,Z5161,Z1524,Z1524⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z6397 u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3317,(R (R Z7094 u71 71) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z918,Z4382,Z918,Z918⟩,⟨(R Z1737 u38 38),Z5734,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2695 116),(R Z6618 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3522,Z7310,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R Z7733 u104 104),(R u1 Z99 1)⟩,⟨(R u88 Z1236 88),Z4560,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u57 Z2074 57),(R Z6058 u70 70),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),(R (R Z6840 u68 68) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4110,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1398 27),Z4692,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6198,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u46 Z3170 46),(R (R Z6991 u70 70) u128 128),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R Z747 u16 16),Z4276,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,Z5366,Z1547,Z1547⟩,⟨(R Z2563 u52 52),Z6521,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3351,(R (R Z7144 u71 71) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z980 91),Z4418,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5847,Z1813,Z1813⟩,⟨(R u101 Z2738 101),Z6704,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3579,Z7360,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3824,(R Z7773 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4594,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),(R Z6082 u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R (R Z6877 u68 68) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4147,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u21 Z1461 21),Z4726,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u46 Z2341 46),Z6254,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3221,(R Z7028 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4310,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1586 91),Z5457,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6552,Z2587,Z2587⟩,⟨Z3401,Z7183,Z3401,Z3401⟩⟩,⟨⟨(R u116 (R u88 Z1033 88) 116),Z4460,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u37 Z1879 37),(R (R Z5957 u68 68) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R (R Z6729 u68 68) u70 70),Z2794,Z2794⟩,⟨Z3633,Z7513,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7521 u128 128),(R u1 Z7 1)⟩,⟨(R u21 Z1049 21),Z4470,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5963 u68 68),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,(R (R Z6737 u68 68) u71 71),Z2802,Z2802⟩⟩,⟨⟨Z320,Z3833,Z7794,Z320⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨(R u108 Z2159 108),(R Z6092 u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2955 57),(R (R Z6885 u70 70) u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4164,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1483,Z4910,Z1483,Z1483⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6264 u104 104),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3257,(R (R Z7036 u70 70) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4320,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1597 91),Z5480,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2619 u52 52),Z6563,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3415,Z7205,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7558,(R u65 Z27 65)⟩,⟨(R u21 Z1105 21),Z4514,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1937 101),(R (R Z5998 u68 68) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2841,(R Z6762 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z4640,Z1355,Z1355⟩,⟨Z2222,(R Z6125 u71 71),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6912 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4206,Z665,Z665⟩,⟨Z1509,Z5115,Z1509,Z1509⟩,⟨Z2429,(R Z6369 u104 104),Z2429,Z2429⟩,⟨Z3276,(R Z7063 u71 71),Z3276,Z3276⟩⟩,⟨⟨Z887,Z4356,Z887,Z887⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5625,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2683 116),Z6593,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3491,Z7262,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3749,(R Z7704 u128 128),(R u1 Z43 1)⟩,⟨Z1168,Z4540,Z1168,Z1168⟩,⟨Z2016,(R (R Z6030 u70 70) u71 71),Z2016,Z2016⟩,⟨(R u116 Z2886 116),(R Z6803 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z497,Z4082,Z497,Z497⟩,⟨(R u91 Z1380 91),Z4670,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),(R (R Z6165 u71 71) u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3132 121),(R (R Z6951 u70 70) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4250,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1532,Z5177,Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z6495,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,(R Z7125 u71 71),Z3322,Z3322⟩⟩,⟨⟨Z930,Z4396,Z930,Z930⟩,⟨Z1763,Z5748,Z1763,Z1763⟩,⟨Z2700,(R Z6623 u104 104),Z2700,Z2700⟩,⟨Z3543,(R Z7319 u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R Z7743 u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4572,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u121 Z2093 121),(R Z6063 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R (R Z6848 u68 68) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z4704,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),Z6214,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u46 Z3178 46),(R Z6999 u70 70),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u80 Z757 80),Z4288,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,Z5414,Z1553,Z1553⟩,⟨Z2574,Z6526,Z2574,Z2574⟩,⟨Z3373,(R Z7164 u71 71),Z3373,Z3373⟩⟩,⟨⟨(R Z1010 u24 24),Z4428,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,Z5870,Z1822,Z1822⟩,⟨Z2757,(R Z6711 u128 128),Z2757,Z2757⟩,⟨Z3598,Z7368,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z7528,(R u1 Z15 1)⟩,⟨(R u21 Z1057 21),Z4486,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1892 101),(R Z5973 u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z6743 u68 68) u71 71),Z2806,Z2806⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3840,(R Z7810 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,Z4612,Z1324,Z1324⟩,⟨Z2181,(R Z6096 u70 70),Z2181,Z2181⟩,⟨(R u121 Z2975 121),(R (R Z6892 u70 70) u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,Z4176,Z621,Z621⟩,⟨Z1496,Z4988,Z1496,Z1496⟩,⟨Z2382,Z6286,Z2382,Z2382⟩,⟨(R Z3262 u128 128),(R Z7043 u71 71),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4327,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1610,Z5490,Z1610,Z1610⟩,⟨(R u116 Z2627 116),(R Z6567 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3434,Z7213,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7565 u128 128),(R u65 Z31 65)⟩,⟨Z1115,Z4520,Z1115,Z1115⟩,⟨(R u37 Z1960 37),(R Z6010 u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2854,(R Z6769 u68 68),Z2854,Z2854⟩⟩,⟨⟨Z465,Z3891,Z465,Z465⟩,⟨(R u27 Z1362 27),Z4648,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2253 108),(R Z6134 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,(R Z6918 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4220,Z670,Z670⟩,⟨Z1513,Z5138,Z1513,Z1513⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,⟨Z3280,(R Z7084 u71 71),Z3280,Z3280⟩⟩,⟨⟨Z898,Z4364,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5649,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2687 116),(R Z6598 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3510,(R Z7269 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R Z7711 u104 104) u128 128),(R u65 Z70 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4547,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6038 u70 70),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R Z6830 u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z507,Z4094,Z507,Z507⟩,⟨(R u91 Z1388 91),Z4678,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2271 108),Z6178,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3142 121),(R (R Z6958 u70 70) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4258,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1539,Z5190,Z1539,Z1539⟩,⟨Z2547,(R Z6502 u104 104),Z2547,Z2547⟩,⟨Z3331,(R Z7134 u71 71),Z3331,Z3331⟩⟩,⟨⟨Z934,Z4406,Z934,Z934⟩,⟨Z1774,Z5770,Z1774,Z1774⟩,⟨(R u37 Z2714 37),(R (R Z6627 u104 104) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3568,Z7350,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z161,Z3814,Z7760,Z161⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4580,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2117,(R Z6067 u70 70),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z6855 u68 68) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,⟨(R u91 Z1423 91),Z4712,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z6224,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u128 128),(R Z7006 u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z776 u71 71),Z4298,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1560 27),Z5441,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2580 116),(R Z6532 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3380,(R (R Z7171 u71 71) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z1015 u24 24) u52 52),Z4442,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5887,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2771,(R (R Z6717 u68 68) u70 70),Z2771,Z2771⟩,⟨Z3614,(R Z7375 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7534,(R u65 Z19 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4498,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1896 101),(R Z5986 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2813,(R Z6748 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u1 Z411 1),Z3859,(R (R Z7817 u104 104) u128 128),(R u1 Z411 1)⟩,⟨Z1331,Z4620,Z1331,Z1331⟩,⟨(R Z2194 u44 44),(R (R Z6100 u70 70) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z6899 u70 70) u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z631,Z4184,Z631,Z631⟩,⟨Z1501,Z5089,Z1501,Z1501⟩,⟨Z2392,Z6358,Z2392,Z2392⟩,⟨Z3268,(R Z7050 u71 71),Z3268,Z3268⟩⟩,⟨⟨(R u1 Z833 1),Z4334,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5503,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2646,(R Z6571 u104 104),Z2646,Z2646⟩,⟨Z3441,Z7245,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7692,Z35⟩,⟨Z1139,Z4527,Z1139,Z1139⟩,⟨(R u37 Z1970 37),(R Z6021 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,(R Z6776 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,⟨(R u27 Z1368 27),Z4656,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2257 108),(R (R Z6139 u71 71) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6924 u70 70) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u46 Z678 46),Z4228,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1517,Z5153,Z1517,Z1517⟩,⟨(R u46 Z2438 46),Z6391,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3284,(R Z7090 u71 71),Z3284,Z3284⟩⟩,⟨⟨Z906,Z4370,Z906,Z906⟩,⟨Z1726,Z5704,Z1726,Z1726⟩,⟨(R u116 Z2692 116),(R Z6610 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3517,(R Z7291 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,Z7730,(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4552,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2064,(R Z6047 u70 70),Z2064,Z2064⟩,⟨(R u57 Z2926 57),(R Z6837 u68 68),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z511,Z4102,Z511,Z511⟩,⟨(R u27 Z1395 27),Z4686,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),Z6193,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3155,(R Z6987 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z739,Z4270,Z739,Z739⟩,⟨Z1544,Z5215,Z1544,Z1544⟩,⟨Z2559,Z6514,Z2559,Z2559⟩,⟨Z3339,(R Z7140 u71 71),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1789,Z5785,Z1789,Z1789⟩,⟨(R u101 Z2729 101),Z6701,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3575,(R Z7354 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3820,(R Z7767 u128 128),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4588,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2135 46),(R (R Z6071 u70 70) u104 104),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z2947 57),(R (R (R Z6862 u68 68) u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4142,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1447,Z4720,Z1447,Z1447⟩,⟨(R u46 Z2333 46),(R Z6231 u128 128),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7013 u70 70) u104 104),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4304,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1570 27),Z5447,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,(R Z6538 u104 104),Z2584,Z2584⟩,⟨Z3386,Z7178,Z3386,Z3386⟩⟩,⟨⟨(R u88 Z1026 88),Z4454,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5951 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2778 u38 38),(R (R (R Z6723 u68 68) u70 70) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3619,(R Z7396 u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7541 u104 104),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),Z4506,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1901 101),(R Z5992 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R Z6755 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R Z7852 u128 128),(R u65 Z434 65)⟩,⟨Z1350,Z4628,Z1350,Z1350⟩,⟨(R u108 Z2200 108),(R Z6105 u71 71),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6906 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4192,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1505,Z5095,Z1505,Z1505⟩,⟨Z2406,Z6363,Z2406,Z2406⟩,⟨Z3272,(R Z7057 u71 71),Z3272,Z3272⟩⟩,⟨⟨(R u65 Z859 65),Z4344,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5591,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u116 Z2678 116),Z6589,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3447,Z7254,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R Z7697 u104 104),(R u1 Z39 1)⟩,⟨(R u21 Z1161 21),Z4534,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1974 37),(R (R Z6026 u68 68) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2867,(R Z6796 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,⟨(R u27 Z1376 27),Z4662,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2262 108),(R Z6151 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),(R (R Z6931 u70 70) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z688,Z4240,Z688,Z688⟩,⟨Z1525,Z5163,Z1525,Z1525⟩,⟨Z2488,(R Z6398 u128 128),Z2488,Z2488⟩,⟨Z3318,(R Z7118 u71 71),Z3318,Z3318⟩⟩,⟨⟨Z920,Z4384,Z920,Z920⟩,⟨Z1759,Z5735,Z1759,Z1759⟩,⟨(R u116 Z2696 116),(R Z6619 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3524,Z7311,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,Z7736,(R u1 Z100 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4562,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u57 Z2076 57),(R Z6059 u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R Z6843 u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z4694,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6200,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3172 46),(R Z6992 u70 70),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z749 u16 16),Z4278,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1548,Z5369,Z1548,Z1548⟩,⟨(R u116 Z2568 116),Z6522,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3352,(R (R Z7147 u71 71) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z985,Z4419,Z985,Z985⟩,⟨Z1814,Z5848,Z1814,Z1814⟩,⟨(R u101 Z2740 101),(R Z6706 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3589,(R Z7361 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3828,(R Z7774 u104 104),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4596,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2147 108),(R Z6083 u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),(R Z6881 u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4148,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1463,Z4728,Z1463,Z1463⟩,⟨(R u46 Z2342 46),Z6258,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3234,(R Z7029 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4312,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1590 91),Z5462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z6558,Z2592,Z2592⟩,⟨Z3403,Z7185,Z3403,Z3403⟩⟩,⟨⟨(R u21 Z1043 21),Z4462,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1880 37),(R (R Z5958 u68 68) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,(R (R (R Z6730 u68 68) u70 70) u128 128),Z2797,Z2797⟩,⟨Z3635,(R Z7514 u104 104),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37135 ok37135)
