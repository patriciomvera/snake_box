import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s29623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 9371954879332323426328) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977629) (lf 806234503990509600) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 122060555403356) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412490009117514285188) (lf 1117002670025932840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171361) (lf 6493947543058389352456) (lf 106115557171361) (lf 106115557171361)) (lf 16175128745)) (node (node (lf 14161240211) (lf 1134990678645768216) (lf 14161240211) (lf 14161240211)) (node (lf 12684992653) (lf 9298194936729743179822) (lf 12684992653) (lf 12684992653)) (node (lf 6376005711) (lf 9445624755439914237964) (lf 6376005711) (lf 6376005711)) (lf 8121131109)) (node (node (lf 51129505521691) (lf 1144052853481914492) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675520925874) (lf 9150593984532266614870) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553853078) (lf 8117360113933724549152) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138711704186634616894))) (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 7084360458003596869660) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557138589) (lf 11006271524) (lf 106115557138589) (lf 106115557138589)) (lf 70925010329633)) (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1384489) (lf 8855247897879028072492) (lf 1384489) (lf 1384489)) (node (lf 15369674957) (lf 7674638242969750470664) (lf 15369674957) (lf 15369674957)) (lf 1117024664419893416)) (node (node (lf 84023517438318590189256710) (lf 864785696119324716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226767) (lf 8855401024664405458996) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580942) (lf 8191075022739054264334) (lf 184724396580942) (lf 184724396580942)) (lf 974935)) (node (node (lf 51131384569869) (lf 900806797093486616) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023615) (lf 806234502379896840) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 7674638258362913259556) (lf 6376104027) (lf 6376104027)) (lf 70927023743073))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 123705863905425) (lf 9298275991627431346204) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592303) (lf 16577429564) (lf 4362592303) (lf 4362592303)) (lf 141302345490593)) (node (node (lf 927837191354310790) (lf 3408249) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879653541) (lf 9150539918246993887276) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575462789254) (lf 78074720927756) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8523669551)) (node (node (lf 270361) (lf 1144009972528431150) (lf 270361) (lf 270361)) (node (lf 11216124835161333661736) (lf 1117002671636545600) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855378520966094717072) (lf 87971265249306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980599019)) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 1112503466565697548) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 122056797306916) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304359002305))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 29139809902627) (lf 7084333443002902364200) (lf 29139809902627) (lf 29139809902627)) (node (lf 1581121) (lf 16577708126) (lf 1581121) (lf 1581121)) (lf 1876069)) (node (node (lf 114910844559501) (lf 1008889885857349643) (lf 114910844559501) (lf 114910844559501)) (node (lf 15772115107) (lf 7084387489496965791790) (lf 15772115107) (lf 15772115107)) (node (lf 12175328519692063621130) (lf 7305649320498383061004) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1007733)) (node (node (lf 32437673631771) (lf 131954818285680) (lf 32437673631771) (lf 32437673631771)) (node (lf 483379) (lf 1080981571735781462) (lf 483379) (lf 483379)) (node (lf 761941) (lf 9445624763136495632410) (lf 761941) (lf 761941)) (lf 14020088513050675216444)) (node (node (lf 88521357582479) (lf 1008916277895102488) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325083) (lf 9529876494) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976408625308) (lf 108864268189756) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195139)))) (node (node (node (node (lf 90119) (lf 3260687) (lf 90119) (lf 90119)) (node (lf 53328528793625) (lf 7895918118056491204636) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311901) (lf 936847139521822752) (lf 68723839311901) (lf 68723839311901)) (lf 9371954918370892693662)) (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 3154452519) (lf 9150593959243499175976) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 6493974564656153624584) (lf 106115288670369) (lf 106115288670369)) (lf 16175112393)) (node (node (lf 5704687641) (lf 1116978479159509020) (lf 5704687641) (lf 5704687641)) (node (lf 103915460010125) (lf 8855274923874838855732) (lf 103915460010125) (lf 103915460010125)) (node (lf 647239) (lf 120955675049996) (lf 647239) (lf 647239)) (lf 16980582645)) (node (node (lf 33537051025421) (lf 6420169582758764707864) (lf 33537051025421) (lf 33537051025421)) (node (lf 466983) (lf 9150666047623862812768) (lf 466983) (lf 466983)) (node (lf 5839167513) (lf 8117414157129253093408) (lf 5839167513) (lf 5839167513)) (lf 1153061709118619838))) (node (node (node (lf 872488965) (lf 3178785) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 7084387479601361141788) (lf 88521357598865) (lf 88521357598865)) (node (lf 103915996946589) (lf 1153019921904435236) (lf 103915996946589) (lf 103915996946589)) (lf 70925010313297)) (node (node (lf 9961593105863866925062) (lf 3342687) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31338833158153) (lf 8265006130714777223212) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358017413252) (lf 7674737322161552801800) (lf 125358017413252) (lf 125358017413252)) (lf 1007723)) (node (node (lf 14429659287) (lf 1080958478233501740) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688749) (lf 9298167918430513791028) (lf 62125695688749) (lf 62125695688749)) (node (lf 184725470445649) (lf 90169483231246) (lf 184725470445649) (lf 184725470445649)) (lf 2023639)) (node (node (lf 103914386186381) (lf 7084306412609045069848) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 936847137911209992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 8117414159328276348964) (lf 14967087323) (lf 14967087323)) (lf 70926889590881))) (node (node (node (lf 4764803079) (lf 3260721) (lf 4764803079) (lf 4764803079)) (node (lf 8265006124671624773784) (lf 963880282023968798) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228243487) (lf 16577511494) (lf 4228243487) (lf 4228243487)) (lf 141302345375905)) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716705222793) (lf 9150593961442522431532) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512009) (lf 6493947545257412608012) (lf 13490512009) (lf 13490512009)) (lf 13503584177087937364014)) (node (node (lf 3825475609) (lf 1080962876280012852) (lf 3825475609) (lf 3825475609)) (node (lf 106114751766697) (lf 9298167925027583557696) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 90170288537626) (lf 1728595) (lf 1728595)) (lf 17114816731)) (node (node (lf 18144022421519) (lf 8264925054926368129048) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 9395658764) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 8117459201921619902512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 7084360464600666636328) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567457) (lf 5682227753418909384712) (lf 70922862567457) (lf 70922862567457)) (lf 16443547813)) (node (node (lf 114910844690577) (lf 756688309945958424) (lf 114910844690577) (lf 114910844690577)) (node (lf 128655344107682) (lf 8486367060699206123566) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794255) (lf 9445471633052583362572) (lf 1794255) (lf 1794255)) (lf 2007267)) (node (node (lf 102815008792731) (lf 1008923973939626070) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 1117015866312949856) (lf 1532083) (lf 1532083)) (node (lf 134155184283858) (lf 120956614574106) (lf 134155184283858) (lf 134155184283858)) (lf 139105067049149)) (node (node (lf 87421577519247) (lf 1144024266716463128) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 1153019920428040206) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 140750105870396) (lf 69825498701855) (lf 69825498701855)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 3195157) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 6641602571436743295004) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570745373) (lf 10737836064) (lf 68723570745373) (lf 68723570745373)) (lf 53332690051153)) (node (node (lf 1206980094170578948) (lf 3227993) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745435815) (lf 9298275998224501112872) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 87970057289736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15369576617)) (node (node (lf 10182981059645553180690) (lf 783718703803252776) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 3154436111) (lf 9150449850652492824628) (lf 3154436111) (lf 3154436111)) (node (lf 647183) (lf 6051225688587089690638) (lf 647183) (lf 647183)) (lf 16980549845)) (node (node (lf 4093911069) (lf 900805697581842456) (lf 4093911069) (lf 4093911069)) (node (lf 1515687) (lf 9372063005305799114848) (lf 1515687) (lf 1515687)) (node (lf 8120967253) (lf 8117504229121800667168) (lf 8120967253) (lf 8120967253)) (lf 2105473))) (node (node (node (lf 2483134469) (lf 3326241) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454623) (lf 8265105201110486532124) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 1112503468981616688) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6510223393)) (node (node (lf 96216999387271) (lf 3309935) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724719606218129416) (lf 9371810775139363586092) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12027736550504854511682) (lf 114358336749576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8523751531)) (node (node (lf 14429708439) (lf 810743600102408238) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 9298023806540972556346) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595473) (lf 108861181181966) (lf 132505178595473) (lf 132505178595473)) (lf 13872528070710259515448)) (node (node (lf 121506840682637) (lf 8412471985918548705304) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543145) (lf 1153019920025387016) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 108862657576996) (lf 14967070931) (lf 14967070931)) (lf 70926621089889))) (node (node (node (lf 4764917767) (lf 3473717) (lf 4764917767) (lf 4764917767)) (node (lf 1335331) (lf 8265105202209998159902) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 16577593424) (lf 12953575583) (lf 12953575583)) (lf 9445746397716005126304)) (node (node (lf 97317584773263) (lf 3416479) (lf 97317584773263) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 9372062976718496792620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712329) (lf 84671790792716) (lf 1712329) (lf 1712329)) (lf 8657969201)) (node (node (lf 828750302635278472) (lf 109964048859200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 9150666030031676768320) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698602707) (lf 8191147086930162090010) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 52231030448159) (lf 8264952076524132401176) (lf 52231030448159) (lf 52231030448159)) (node (lf 1531963) (lf 1153019920293822476) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 8191291214212866113584) (lf 139103322218709) (lf 139103322218709)) (lf 141303419248833))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88255274414894044026257412) (lf 8265006128515753967656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288176160) (lf 8190984947447971807240) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 6913024071)) (node (node (lf 7674638256168252850316) (lf 837753103238774808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941055082509) (lf 1080973873409556526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712333) (lf 8191147079233580695564) (lf 1712333) (lf 1712333)) (lf 2023635)) (node (node (lf 981871590655615122) (lf 1117015862554853472) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639461) (lf 1144040762612105318) (lf 3825639461) (lf 3825639461)) (node (lf 52232641372183) (lf 140747824168986) (lf 52232641372183) (lf 52232641372183)) (lf 1153060609606975708)) (node (node (lf 122608365592719) (lf 8265105198911463276568) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 891811142845382682) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 8191345269503022563398) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681)))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820312) (lf 8855211860285916020764) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021045) (lf 891811143516471332) (lf 139100906021045) (lf 139100906021045)) (lf 8657838175)) (node (node (lf 95118293082253) (lf 3244381) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 7084360466799689891884) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 7674584199774221926408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1117024664420122824)) (node (node (lf 2080579607) (lf 1008898685172187176) (lf 2080579607) (lf 2080579607)) (node (lf 11879702671) (lf 1008916279774150708) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 9445426598155821203470) (lf 14966972615) (lf 14966972615)) (lf 16443416757)) (node (node (lf 51131384602653) (lf 8855139800492854706200) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466535) (lf 9372081028500401651824) (lf 1466535) (lf 1466535)) (node (lf 1549291054145634328) (lf 120957017227296) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 70927023841345))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 106113677893777) (lf 9150593952646429409308) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298010295745849426076) (lf 990895284127760444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 141302345490653)) (node (node (lf 783713206245908614) (lf 3424627) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879653543) (lf 1117002670294368300) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044231) (lf 6051171644292049518604) (lf 127008023044231) (lf 127008023044231)) (lf 8523751471)) (node (node (lf 2214797335) (lf 963865987433283630) (lf 2214797335) (lf 2214797335)) (node (lf 11215908654132681343016) (lf 963880284305670208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 132505178546321) (lf 120955809267726) (lf 132505178546321) (lf 132505178546321)) (lf 2056315)) (node (node (lf 990879889489084556) (lf 6862963498122637312024) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639529) (lf 806232303625043980) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 114360215797796) (lf 16846119067) (lf 16846119067)) (lf 116061638510497148122693696))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 7084324435803647606824) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 14765416540) (lf 17114325179) (lf 17114325179)) (lf 15772459235)) (node (node (lf 97316510998665) (lf 3539327) (lf 97316510998665) (lf 97316510998665)) (node (lf 12550774947) (lf 7896017207143898185774) (lf 12550774947) (lf 12550774947)) (node (lf 745551) (lf 7674566187574735667212) (lf 745551) (lf 745551)) (lf 17248952497)) (node (node (lf 828750302635278472) (lf 1144019868133081152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 9372062987713613070400) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 103364428267546) (lf 1744981) (lf 1744981)) (lf 68727329235005)) (node (node (lf 88521357615255) (lf 8855301930079440338968) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528627387) (lf 806234502782550030) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265136760400524181660) (lf 122057602613296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9482770506746634698944))) (node (node (node (lf 92919001325701) (lf 3260743) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229502117) (lf 9371810772940340330536) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 5903597689503081414664) (lf 106115691323553) (lf 106115691323553)) (lf 16175128805)) (node (node (lf 188435) (lf 963853892805378072) (lf 188435) (lf 188435)) (node (lf 12685025453) (lf 9150593962542034059310) (lf 12685025453) (lf 12685025453)) (node (lf 1679501) (lf 103363488743436) (lf 1679501) (lf 1679501)) (lf 1859763)) (node (node (lf 1286173) (lf 1135039057157390448) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 8265105231896812109908) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 90170691190816) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609204125884)) (node (node (lf 8191210140627843104910) (lf 8486511163792654336024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 1112511164086730778) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 8191345275000580702288) (lf 123710025162911) (lf 123710025162911)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 9150666008041444212760) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 846775146974248992) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 9445732885811436437596) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7379454317793297612932) (lf 3178833) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8412526037914533249156) (lf 1135017068535447592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557105825) (lf 8117261021547782684680) (lf 106115557105825) (lf 106115557105825)) (lf 16711999657)) (node (node (lf 945853788618670227) (lf 774704907478728732) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915728511141) (lf 9298276001523035996206) (lf 103915728511141) (lf 103915728511141)) (node (lf 663631) (lf 8117504218126684389388) (lf 663631) (lf 663631)) (lf 8121131061)) (node (node (lf 1946378253) (lf 5829873772398985314328) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 9298167937122211463254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 8191147090228696973344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358985951))) (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (node (lf 88521357631633) (lf 900818891990007836) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557073053) (lf 12013830180) (lf 106115557073053) (lf 106115557073053)) (lf 6510321745)) (node (node (lf 918828892453707908) (lf 3277151) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663461) (lf 9297969755648862617644) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369674885) (lf 96766150443016) (lf 15369674885) (lf 15369674885)) (lf 1117024664285675688)) (node (node (lf 10268893331) (lf 109962706681900) (lf 10268893331) (lf 10268893331)) (node (lf 855780697969049742) (lf 9298122882434240004148) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184725470322766) (lf 87970459942926) (lf 184725470322766) (lf 184725470322766)) (lf 2040055)) (node (node (lf 88521223397517) (lf 8264852997332330070040) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 1112479277041090568) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 8117360116132747804708) (lf 8255152219) (lf 8255152219)) (lf 70927023743041))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 123708011454617) (lf 9372062967922403770396) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 1112503470458011718) (lf 4362592287) (lf 4362592287)) (lf 141302345474257)) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716168319113) (lf 8265105209906579554348) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865442438) (lf 9445372553860781031436) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13503584177088205996110)) (node (node (lf 204809) (lf 837768496401563700) (lf 204809) (lf 204809)) (node (lf 97318524526737) (lf 1144024269400817728) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906966672) (lf 6493992588950267789338) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980599003)) (node (node (lf 18144022454287) (lf 9150359763266782461976) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 990890333708189708) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 140748495257636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358969569))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 29140078338083) (lf 9150368779262130241576) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356162593) (lf 17181335680) (lf 35738356162593) (lf 35738356162593)) (lf 1876195)) (node (node (lf 97317584773257) (lf 1008889885857701912) (lf 97317584773257) (lf 97317584773257)) (node (lf 102266259734690) (lf 9150422825756193669166) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 7674584201973245181964) (lf 1695949) (lf 1695949)) (lf 111830139851395718072385586)) (node (node (lf 50031738740763) (lf 136352864796792) (lf 50031738740763) (lf 50031738740763)) (node (lf 417827) (lf 1117010368754810966) (lf 417827) (lf 417827)) (node (lf 7852499029) (lf 8117504225823265783834) (lf 7852499029) (lf 7852499029)) (lf 14020102025498824769596)) (node (node (lf 105014166282383) (lf 1080973871933161496) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845889723) (lf 12013649934) (lf 16845889723) (lf 16845889723)) (node (lf 1826911) (lf 114361826410556) (lf 1826911) (lf 1826911)) (lf 3227907)))) (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 8264852999531353325596) (lf 53330676293663) (lf 53330676293663)) (node (lf 33538661785629) (lf 1112503467907874848) (lf 33538661785629) (lf 33538661785629)) (lf 9371950412022486253726)) (node (node (lf 122891) (lf 3293521) (lf 122891) (lf 122891)) (node (lf 6912548903) (lf 9298167911833444024360) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 6936696422425988169736) (lf 141300197695665) (lf 141300197695665)) (lf 16175112361)) (node (node (lf 5704687645) (lf 1134992877669023772) (lf 5704687645) (lf 5704687645)) (node (lf 846773498580074636) (lf 9297996781644673400884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302181903) (lf 122055186694156) (lf 5302181903) (lf 5302181903)) (lf 16712114405)) (node (node (lf 51129237069837) (lf 6641530511643681980440) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123072213014) (lf 9298240000213807661152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967255) (lf 103364830920736) (lf 8120967255) (lf 8120967255)) (lf 9445881521099733975230))) (node (node (node (lf 73733) (lf 3211553) (lf 73733) (lf 73733)) (node (lf 123705863954585) (lf 7822284264148849655836) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 1112497971423395888) (lf 139100905971885) (lf 139100905971885)) (lf 53332555735073)) (node (node (lf 9961593105864873598986) (lf 3162479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920724719606218145828) (lf 8855301941074556616748) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125358554284164) (lf 108860778528776) (lf 125358554284164) (lf 125358554284164)) (lf 1925347)) (node (node (lf 10671546515) (lf 1116987275252531244) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 9298239976024551850036) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 7674638246268285353998) (lf 123709085573321) (lf 123709085573321)) (lf 2039929)) (node (node (lf 121506572230797) (lf 900812294651707416) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543157) (lf 990890333439754248) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 103365099356196) (lf 14832853203) (lf 14832853203)) (lf 70926889590849))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671624773776) (lf 1008916278297755678) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523341855) (lf 13959299123) (lf 8523341855) (lf 8523341855)) (lf 1153045214564942032)) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416589993) (lf 9298167914032467279916) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 6936669403027247153164) (lf 14027399367) (lf 14027399367)) (lf 13503584173789402480686)) (node (node (lf 3825410057) (lf 1135006071808557108) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607917) (lf 9371954901322555981888) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 6936768489915630878746) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 52229017165847) (lf 7084360455804573614104) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622825) (lf 12013633548) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 8191246178216592326704) (lf 123709890978005) (lf 123709890978005)) (lf 141304224751809))) (node (node (node (lf 22541666164743) (lf 3375425) (lf 22541666164743) (lf 22541666164743)) (node (lf 88253503491431971867082756) (lf 9297969753449839362088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 6051162634893771505672) (lf 70922862469153) (lf 70922862469153)) (lf 1876133)) (node (node (lf 6493974569610265067656) (lf 774702708455473176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128655344124066) (lf 9298023799943902789678) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925327) (lf 7305703363693911605260) (lf 1925327) (lf 1925327)) (lf 2007251)) (node (node (lf 120407194837147) (lf 1080981567977685078) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 1135030264822464608) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 9445723842328297963546) (lf 1761367) (lf 1761367)) (lf 141304224719069)) (node (node (lf 105014032031887) (lf 7896161310237346398232) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 806232304564568090) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 8117504250012521594950) (lf 69825364418591) (lf 69825364418591)) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 6862963500321660567580) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899516968988) (lf 12013797408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 70925010329693)) (node (node (lf 1206988890263601156) (lf 3277145) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11342766215) (lf 9372080988917983051816) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 9445453616455050592264) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712081609)) (node (node (lf 10182981059645284696068) (lf 810740301567524904) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4228243471) (lf 9298023803242437673012) (lf 4228243471) (lf 4228243471)) (node (lf 14027448519) (lf 6493947546356924235790) (lf 14027448519) (lf 14027448519)) (lf 16980549813)) (node (node (lf 6241394717) (lf 7822122132363240767512) (lf 6241394717) (lf 6241394717)) (node (lf 1515671) (lf 9372081019704308629600) (lf 1515671) (lf 1515671)) (node (lf 6510256153) (lf 8191291205416773091360) (lf 6510256153) (lf 6510256153)) (lf 70927023841401))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 88521223381137) (lf 8855401011470265925660) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808194401697964) (lf 1112511165563125808) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8657838113)) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 92919941079177) (lf 963880282963492908) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512300269574) (lf 120955406614536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584178223)) (node (node (lf 14429642887) (lf 837765197866680366) (lf 14429642887) (lf 14429642887)) (node (lf 62125695672361) (lf 9371810782835944980538) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 8117504219226196017166) (lf 132505178579089) (lf 132505178579089)) (lf 17249018101)) (node (node (lf 121508719763613) (lf 9297915701458217795608) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362543129) (lf 806222408020246540) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 9445624768634053771300) (lf 16846151899) (lf 16846151899)) (lf 70926621089857))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 11208532131) (lf 8486466131094915432478) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 1153057308252569680) (lf 17114341567) (lf 17114341567)) (lf 1153045214564843680)) (node (node (lf 114909770817679) (lf 3441021) (lf 114909770817679) (lf 114909770817679)) (node (lf 11745468579) (lf 9372080991117006307372) (lf 11745468579) (lf 11745468579)) (node (lf 14027399305) (lf 6493974566855176880140) (lf 14027399305) (lf 14027399305)) (lf 7583965233)) (node (node (lf 87971199107208) (lf 1008911879311720512) (lf 87971199107208) (lf 87971199107208)) (node (lf 8855301943827497320616) (lf 9298239982621621616704) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 96767358402586) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 34636696870927) (lf 900822190256504856) (lf 34636696870927) (lf 34636696870927)) (node (lf 11585104751533025091634) (lf 806229005224329230) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 114361021104176) (lf 123709890928797) (lf 123709890928797)) (lf 9482770506747171700960))) (node (node (node (lf 9740061028098481635332) (lf 3162439) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 8486367057400671240232) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268019740704) (lf 76974940848136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15504007367)) (node (node (lf 7674638256168252850312) (lf 864774701003046936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538393350157) (lf 1144024268192858158) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832771277) (lf 96766418878476) (lf 14832771277) (lf 14832771277)) (lf 2056403)) (node (node (lf 981886983952629915) (lf 1135030261064368224) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074917) (lf 1144046260170244208) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 6936714450018637217824) (lf 122609976631495) (lf 122609976631495)) (lf 1153060609606975676)) (node (node (lf 7010483411371519295630) (lf 8855401009271242670104) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 1112497969947000858) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424395685918) (lf 120959567364166) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225564) (lf 9297933718055750565916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399599773) (lf 936847139790258212) (lf 103916399599773) (lf 103916399599773)) (lf 6510338081)) (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419399) (lf 900818893063749676) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 8117306057544056471560) (lf 581699) (lf 581699)) (lf 1117024664420122792)) (node (node (lf 5838675991) (lf 783720902826508332) (lf 5838675991) (lf 5838675991)) (node (lf 97318524477583) (lf 1144024268595511348) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 6051252710184853962766) (lf 13893165199) (lf 13893165199)) (lf 991351)) (node (node (lf 4093878285) (lf 9150287705672744402968) (lf 4093878285) (lf 4093878285)) (node (lf 1466519) (lf 9372081032898448162936) (lf 1466519) (lf 1466519)) (node (lf 12691900407449786155032) (lf 122056528871456) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 70927023808625))) (node (node (node (lf 11074117765) (lf 3375401) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 9298167905236374257692) (lf 123705863938193) (lf 123705863938193)) (node (lf 9298023808193998979228) (lf 12616958003) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123710025212065)) (node (node (lf 927828394321764486) (lf 3539315) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11342766217) (lf 1144024268058640428) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575865450695) (lf 6493893502061884063756) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8523702375)) (node (node (lf 2214797335) (lf 1008901983707070510) (lf 2214797335) (lf 2214797335)) (node (lf 11216124826914795126824) (lf 1008916280579457088) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353681) (lf 122055320911886) (lf 132506252353681) (lf 132506252353681)) (lf 8389615675)) (node (node (lf 990895282853224602) (lf 7084324427007554584600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526453) (lf 1112485874379390988) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 8191345250811324891172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 116061638510494949099438144))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 1859747) (lf 900814494748737576) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 14764925020) (lf 12819226783) (lf 12819226783)) (lf 15369789603)) (node (node (lf 114908697043081) (lf 3211649) (lf 114908697043081) (lf 114908697043081)) (node (lf 15772000419) (lf 8855247898978539700270) (lf 15772000419) (lf 15772000419)) (node (lf 876623) (lf 8117288045344570212364) (lf 876623) (lf 876623)) (lf 16174948529)) (node (node (lf 101165808427144) (lf 116561655496788) (lf 101165808427144) (lf 101165808427144)) (node (lf 8855301943827363070096) (lf 9372081002112122585152) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241820755) (lf 7674737332057157451802) (lf 6241820755) (lf 6241820755)) (lf 14020102025499227619388)) (node (node (lf 88521357615247) (lf 9298023787849274884120) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107355) (lf 846775145766289422) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 140749300564016) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9482770504547611443392))) (node (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 963880282695057448) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744817) (lf 6051171642093026263048) (lf 141300197744817) (lf 141300197744817)) (lf 16711999717)) (node (node (lf 221203) (lf 1008889889079164952) (lf 221203) (lf 221203)) (node (lf 11879686285) (lf 9298167915131978907694) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 7674737324360576057356) (lf 14832738445) (lf 14832738445)) (lf 1728691)) (node (node (lf 2214830107) (lf 1144046256412147824) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 9150548947436481200212) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951430) (lf 9445471644047699640352) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 8855446045267516456984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 12013748250) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025097375) (lf 120960238452816) (lf 123710025097375) (lf 123710025097375)) (lf 3244301))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 9372080980121890029592) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221912093) (lf 1112492472791433248) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 140752253354076) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7379454317793767399558) (lf 3211601) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8412526040113556504708) (lf 1144024267790204968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 84671522357256) (lf 141300197728433) (lf 141300197728433)) (lf 15503794345)) (node (node (lf 1946361875) (lf 810733704497758236) (lf 1946361875) (lf 1946361875)) (node (lf 97318390243469) (lf 7084387492795500675124) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 8191291194421656813580) (lf 5436465167) (lf 5436465167)) (lf 8389566517)) (node (node (lf 4093878299) (lf 6198808653873847435288) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675319574692) (lf 9371954913417183887446) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272597) (lf 96767761055776) (lf 6510272597) (lf 6510272597)) (lf 141304358756543))) (node (node (node (lf 89070240841860) (lf 3359007) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677910173) (lf 8264952078723155656732) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 11006828580) (lf 139101174472877) (lf 139101174472877)) (lf 8657838173)) (node (node (lf 1171471) (lf 3293535) (lf 1171471) (lf 1171471)) (node (lf 22542605918217) (lf 7084387488397454164012) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554317000) (lf 8117414143935113560072) (lf 125358554317000) (lf 125358554317000)) (lf 1925227)) (node (node (lf 10671562903) (lf 963864887921655852) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756686) (lf 8117306060842591354894) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2089207)) (node (node (lf 103914654638235) (lf 6641584554839210524696) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023591) (lf 846775145363636232) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 8191147092427720228900) (lf 6241869851) (lf 6241869851)) (lf 70927023611969))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454609) (lf 9372080982320913285148) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 999907980940656710) (lf 4228341791) (lf 4228341791)) (lf 123709890896033)) (node (node (lf 88520417992845) (lf 3473785) (lf 88520417992845) (lf 88520417992845)) (node (lf 12416524453) (lf 8855401020266358947884) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 5903651734897633214476) (lf 14027399367) (lf 14027399367)) (lf 13503521123394619293742)) (node (node (lf 466969) (lf 864790094165835828) (lf 466969) (lf 466969)) (node (lf 106114751783057) (lf 8855446067257749012544) (lf 106114751783057) (lf 106114751783057)) (node (lf 8855446076609906933904) (lf 7674584209669826576410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16980598971)) (node (node (lf 34636831121435) (lf 9297933715856727310360) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526425) (lf 999897532962947084) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 103365904662576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358969537))) (node (node (node (lf 13356032135) (lf 3195197) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 9297942731852075089960) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 17181892736) (lf 35738221944865) (lf 35738221944865)) (lf 15369789605)) (node (node (lf 114909770817673) (lf 702645114417414168) (lf 114909770817673) (lf 114909770817673)) (node (lf 128654538801314) (lf 9297996778346138517550) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794253) (lf 8191093036038052151308) (lf 1794253) (lf 1794253)) (lf 2023669)) (node (node (lf 85232590831888008332066826) (lf 138551888052348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 1144031966519083094) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 8191291202118238208026) (lf 14832804051) (lf 14832804051)) (lf 141304224768221)) (node (node (lf 122606352326799) (lf 1117002668952191000) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845856923) (lf 9530433550) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 120958896275516) (lf 69825498701911) (lf 69825498701911)) (lf 3326211)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 35736342732825) (lf 9371657643955939688476) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 990890335050367008) (lf 68723570810925) (lf 68723570810925)) (lf 1843297)) (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 6912598055) (lf 9371954888128416448552) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 7305631303900850290696) (lf 141300197695649) (lf 141300197695649)) (lf 16711983305)) (node (node (lf 10182836931263069306884) (lf 1144000076923781148) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 9445732841830971326476) (lf 778319) (lf 778319)) (lf 16712114389)) (node (node (lf 51131384569883) (lf 6862891440528599253016) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515699) (lf 9372026976508780085344) (lf 1515699) (lf 1515699)) (node (lf 6510272537) (lf 7674737335355692335136) (lf 6510272537) (lf 6510272537)) (lf 1153061708849987774))) (node (node (node (lf 2483101701) (lf 3244321) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 8265006121918684200988) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100905971869) (lf 936845484885434416) (lf 139100905971869) (lf 139100905971869)) (lf 70925010313249)) (node (node (lf 81605370723245044522893318) (lf 3260783) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920688686960707141640) (lf 9150449846254446313516) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 125358554316932) (lf 8117504215927661133832) (lf 125358554316932) (lf 125358554316932)) (lf 2056427)) (node (node (lf 14429642899) (lf 1135001673762045996) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 8265006138411358617658) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 96766553096206) (lf 132506252353743) (lf 132506252353743)) (lf 8658034805)) (node (node (lf 121508719730843) (lf 7895963151853741735960) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639465) (lf 12013600776) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 7674737337554715590692) (lf 16846135515) (lf 16846135515)) (lf 70926889525313))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 8265006124671624741008) (lf 1117002669354844190) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575611) (lf 13960110160) (lf 12953575611) (lf 12953575611)) (lf 1013431976714698912)) (node (node (lf 97316511015049) (lf 3375485) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653513) (lf 9298239971626505338924) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614601) (lf 7674539165976971395084) (lf 114912455614601) (lf 114912455614601)) (lf 1974385)) (node (node (lf 88520954929289) (lf 864793392700719162) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 9298194946625347829824) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 7305703371390492999706) (lf 14698586323) (lf 14698586323)) (lf 16846250171)) (node (node (lf 34636831121423) (lf 900818891721572376) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 9396215820) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 108863462883376) (lf 121510733455517) (lf 121510733455517)) (lf 141304224686273))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88255274414894044227608610) (lf 7084387486198430908456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241712) (lf 7305541231908302716936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16443547813)) (node (node (lf 7674566190327676371080) (lf 783709907710230552) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1417261) (lf 963880283097710638) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 7674638245168773726220) (lf 1925339) (lf 1925339)) (lf 2007219)) (node (node (lf 102815008776339) (lf 1144031962760986710) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466515) (lf 1144037464077221984) (lf 1466515) (lf 1466515)) (node (lf 5839151175) (lf 122056126218266) (lf 5839151175) (lf 5839151175)) (lf 141304224522429)) (node (node (lf 122606218076303) (lf 8265096191712208519192) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026797) (lf 806234503587856410) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 8191291226307494019142) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 7084324429206577840156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665325) (lf 16577200160) (lf 103916399665325) (lf 103916399665325)) (lf 53332690051105)) (node (node (lf 1206988891270258698) (lf 3178845) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15503532199) (lf 7084333445201925619756) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 6493992579054663139336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16712081577)) (node (node (lf 10182981059645553131524) (lf 864783497096069160) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11879702695) (lf 9371810779537410097204) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 6936669404126758780942) (lf 14966989007) (lf 14966989007)) (lf 16443547861)) (node (node (lf 33537319477261) (lf 7895909108658213191704) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023609) (lf 9298276037806919712880) (lf 2023609) (lf 2023609)) (node (lf 8120868889) (lf 114359947362336) (lf 8120868889) (lf 8120868889)) (lf 70927023841393))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 9371909845535072895004) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 12013928496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70925010214945)) (node (node (lf 96217938911367) (lf 3359091) (lf 96217938911367) (lf 96217938911367)) (node (lf 11342766245) (lf 1008916279237279788) (lf 11342766245) (lf 11342766245)) (node (lf 12027736546106338197510) (lf 122054918258696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523751527)) (node (node (lf 7895918115861830975622) (lf 864786795630952494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 1144024268998164538) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 8191291195521168441358) (lf 132506252353737) (lf 132506252353737)) (lf 17249018041)) (node (node (lf 121508719730829) (lf 9371702677753190219800) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120705081) (lf 806229005090111500) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 8117504231320823922724) (lf 14967070875) (lf 14967070875)) (lf 70926620958785))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 8855401012569777553438) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 999920075568562268) (lf 12819325103) (lf 12819325103)) (lf 1153045214430625952)) (node (node (lf 114910844559503) (lf 3539325) (lf 114910844559503) (lf 114910844559503)) (node (lf 12550791341) (lf 6862999539014284247086) (lf 12550791341) (lf 12550791341)) (node (lf 1646729) (lf 6936696424625011425292) (lf 1646729) (lf 1646729)) (lf 70926083956785)) (node (node (lf 101165808427158) (lf 1116998270368809024) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855234388183685070992) (lf 9372026958916594040896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569875) (lf 7305757414586021543962) (lf 14698569875) (lf 14698569875)) (lf 68727731888189)) (node (node (lf 52228882915343) (lf 8264979098121896673304) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819341499) (lf 1112473779885522958) (lf 12819341499) (lf 12819341499)) (node (lf 139103053717661) (lf 8191345257408394657840) (lf 139103053717661) (lf 139103053717661)) (lf 9482770506747171700928))) (node (node (node (lf 1188972293469052932) (lf 3211591) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 125906229436579) (lf 9150449844055423057960) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228420168508112928) (lf 9445363544462503018504) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 15503777959)) (node (node (lf 7674638256168252833928) (lf 109961364504600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538124849165) (lf 8265105211006091182126) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432077) (lf 7305757406889440149516) (lf 14027432077) (lf 14027432077)) (lf 2056371)) (node (node (lf 981886983818403986) (lf 1144037460319125600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 1144050658216755320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 7674584212968361459744) (lf 122609976631447) (lf 122609976631447)) (lf 1153060609606779068)) (node (node (lf 8191075032088930599054) (lf 9150548914451132366872) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504349) (lf 990890334647713818) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195735) (lf 122059079008326) (lf 123710025195735) (lf 123710025195735)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225560) (lf 7084333436405832597532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021037) (lf 1112503468176310308) (lf 139100906021037) (lf 139100906021037)) (lf 70925010329681)) (node (node (lf 918820095555379332) (lf 3342685) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503581351) (lf 7896017206044386557996) (lf 15503581351) (lf 15503581351)) (node (lf 15369674953) (lf 8191093033839028895752) (lf 15369674953) (lf 15369674953)) (lf 1080990369708572840)) (node (node (lf 5838659603) (lf 810742500590780460) (lf 5838659603) (lf 5838659603)) (node (lf 105015240155279) (lf 8265105214304626065460) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 6936696425724523053070) (lf 14966972559) (lf 14966972559)) (lf 1040503)) (node (node (lf 6241361933) (lf 9297861658262689251352) (lf 6241361933) (lf 6241361933)) (node (lf 1564839) (lf 806221308240166920) (lf 1564839) (lf 1564839)) (node (lf 1549304248956256280) (lf 9445732852826087604256) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 70927023808609))) (node (node (node (lf 1155205) (lf 3424553) (lf 1155205) (lf 1155205)) (node (lf 123708011454621) (lf 9371954881531346681884) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 12617932860) (lf 1564735) (lf 1564735)) (lf 141302345490641)) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716705222821) (lf 7896161321232462676012) (lf 101716705222821) (lf 101716705222821)) (node (lf 963883583378350214) (lf 7305550241306580729868) (lf 963883583378350214) (lf 963883583378350214)) (lf 7181492271)) (node (node (lf 1677910025) (lf 1035923581471342638) (lf 1677910025) (lf 1677910025)) (node (lf 11216124835161333678124) (lf 1035937878343729216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8855446076609906966728) (lf 140747018862606) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523833403)) (node (node (lf 990895282651873420) (lf 7822194189957278826520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622761) (lf 891811141905858572) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 141304359002361))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 8855211866882985787432) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 16577691740) (lf 17114325167) (lf 17114325167)) (lf 15772475619)) (node (node (lf 97317584773261) (lf 3309953) (lf 97317584773261) (lf 97317584773261)) (node (lf 15772115117) (lf 9150395804158429397038) (lf 15772115117) (lf 15772115117)) (node (lf 647179) (lf 8191075021639542636556) (lf 647179) (lf 647179)) (lf 141303419117745)) (node (node (lf 1269787) (lf 117661167124566) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 1144030867007455316) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 8191246166121964421146) (lf 6241820755) (lf 6241820755)) (lf 114852675792889672658288700)) (node (node (lf 105014166282395) (lf 9371810764144247308312) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845873339) (lf 990890333842407438) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811278492) (lf 7674737350748855124028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9482761497348356702400))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 1026930677478359080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 78074452492296) (lf 141300197744801) (lf 141300197744801)) (lf 15504023721)) (node (node (lf 10403111059) (lf 1080947483117223960) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 9371954891426951331886) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 8191246158425383026700) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 18143888236557) (lf 1135043455203901560) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163571364) (lf 9150593983432754987092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553951382) (lf 7305703374689027883040) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658083935)) (node (node (lf 8191210140077751713934) (lf 9150593950447406153752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 16577151002) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 122059750096976) (lf 122610245099679) (lf 122610245099679)) (lf 3260685))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 35736342749209) (lf 7084261378811794538524) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311917) (lf 891811143248035872) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 140752387571806) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 7379454317793767399556) (lf 3244369) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8412526040113757855876) (lf 8265105207707556298792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728417) (lf 6051252706886319079432) (lf 141300197728417) (lf 141300197728417)) (lf 16712081637)) (node (node (lf 5704491033) (lf 963856091828633628) (lf 5704491033) (lf 5704491033)) (node (lf 103915728511117) (lf 8264979113515059462196) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 114358605185036) (lf 6375989319) (lf 6375989319)) (lf 7852564533)) (node (node (lf 6241361947) (lf 6346382606463792283672) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 9372026971011221946454) (lf 516153) (lf 516153)) (node (lf 8120885333) (lf 7305757417884556427296) (lf 8120885333) (lf 8120885333)) (lf 1153061709118619870))) (node (node (node (lf 1089541) (lf 3440927) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 8855247889082935050268) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472861) (lf 16577232932) (lf 139101174472861) (lf 139101174472861)) (lf 6510321697)) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26940786647049) (lf 9297996777246626889772) (lf 26940786647049) (lf 26940786647049)) (node (lf 116561924391044) (lf 103363220307976) (lf 116561924391044) (lf 116561924391044)) (lf 876643)) (node (node (lf 10268893319) (lf 1008900884195442732) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 8855446060660679245876) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271053890756686) (lf 8191093037137563779086) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023655)) (node (node (lf 121506840682651) (lf 6862945483724127797272) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 891811141637423112) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 96768029491236) (lf 6376087579) (lf 6376087579)) (lf 70926889590897))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 8264866511433774596240) (lf 8265006123018195828766) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341883) (lf 13289021510) (lf 8523341883) (lf 8523341883)) (lf 141302345474209)) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 11342749833) (lf 9150548925446248644652) (lf 11342749833) (lf 11342749833)) (node (lf 1646791) (lf 6051225687487578062860) (lf 1646791) (lf 1646791)) (lf 13503584177088205799470)) (node (node (lf 2214797321) (lf 109963243552820) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849681) (lf 9150593972437638709312) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609772716176) (lf 8117306067439661121562) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114816747)) (node (node (lf 52229017165851) (lf 900815593186639896) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 1112511163147206668) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 7674737344151785357360) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358904001))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29139809902597) (lf 6862999535715749363752) (lf 29139809902597) (lf 29139809902597)) (node (lf 70922862567473) (lf 5239505895649074839560) (lf 70922862567473) (lf 70922862567473)) (lf 2007269)) (node (node (lf 114910844559497) (lf 711652313672171544) (lf 114910844559497) (lf 114910844559497)) (node (lf 128655344124076) (lf 900825490267832366) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925325) (lf 90169349013516) (lf 1925325) (lf 1925325)) (lf 2056437)) (node (node (lf 85232590957988797898440714) (lf 139651399680126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 1080987069293920352) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 114359544709146) (lf 16443482325) (lf 16443482325)) (lf 141304224768189)) (node (node (lf 122608365609119) (lf 1135017067461705752) (lf 122608365609119) (lf 122608365609119)) (node (lf 9224227824150620029082) (lf 16577052686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 122058407919676) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 7084306414808068325404) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 999897534305124384) (lf 68723570810909) (lf 68723570810909)) (lf 6510338141)) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 11342766243) (lf 9372026945722454507560) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 8191075019440519381000) (lf 141300197630113) (lf 141300197630113)) (lf 16711983273)) (node (node (lf 10182981046451145162756) (lf 1008893187614048286) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3288719375) (lf 8265006135112823734324) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (lf 16712114357)) (node (node (lf 2214830093) (lf 7084252369413516525592) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 9298276029010826690656) (lf 1564857) (lf 1564857)) (node (lf 8120885273) (lf 108862389141536) (lf 8120885273) (lf 8120885273)) (lf 1148555360443547838))) (node (node (node (lf 106501) (lf 3277089) (lf 106501) (lf 106501)) (node (lf 123705863954577) (lf 1144024266984898588) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905906333) (lf 936845487502917680) (lf 139100905906333) (lf 139100905906333)) (lf 8657838161)) (node (node (lf 87420906365063) (lf 3285391) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920724715757726105608) (lf 9298023798844391161900) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 8191291192222633558024) (lf 1630279) (lf 1630279)) (lf 7584178279)) (node (node (lf 10671546503) (lf 1144008873016803372) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446959) (lf 9150449853951027707962) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573265) (lf 103363622961166) (lf 123709085573265) (lf 123709085573265)) (lf 8658034745)) (node (node (lf 103914654638221) (lf 8264898033328603856920) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 16577003528) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 8117459195324550135844) (lf 14832853147) (lf 14832853147)) (lf 70926889394241))) (node (node (node (lf 4764852231) (lf 3424565) (lf 4764852231) (lf 4764852231)) (node (lf 8265006124671490523280) (lf 1144024267119116318) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 13959618640) (lf 12953575599) (lf 12953575599)) (lf 1153045214564941984)) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524425) (lf 9298276000423524368428) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 8117261023746805940236) (lf 13490512009) (lf 13490512009)) (lf 8657969233)) (node (node (lf 101715631349897) (lf 1135009370343440442) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751733905) (lf 9371981922920320254016) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 7674638252865355120666) (lf 14295916691) (lf 14295916691)) (lf 16846119099)) (node (node (lf 52229017165839) (lf 7896017195049270280216) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 16577036300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 8117504237917893689392) (lf 139103053766813) (lf 139103053766813)) (lf 141303956250817))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 88255274378863047984037892) (lf 9297996775047603634216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241696) (lf 7674476113383164837896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 810731505474502680) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538393350181) (lf 1008916279371497518) (lf 33538393350181) (lf 33538393350181)) (node (lf 128657491869900) (lf 8117360102938608271372) (lf 128657491869900) (lf 128657491869900)) (lf 2023651)) (node (node (lf 837756402579759250) (lf 1080987065535823968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 1144039663100477540) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 9445732849527552720922) (lf 6376054855) (lf 6376054855)) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 9150539907251877609496) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 1112492472388780058) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 114362497499206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652056) (lf 900814493943431196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 846775147242684452) (lf 103916399665309) (lf 103916399665309)) (lf 6510338129)) (node (node (lf 9887652997285959254020) (lf 3195229) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419427) (lf 6862999537914772619308) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 6936714436824497684488) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16174882985)) (node (node (lf 10182981059645553180676) (lf 109962438246440) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819243183) (lf 963880283500363828) (lf 12819243183) (lf 12819243183)) (node (lf 14027448463) (lf 84671925010446) (lf 14027448463) (lf 14027448463)) (lf 16443547829)) (node (node (lf 51129505521677) (lf 8264843990133075312664) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564851) (lf 9372063014101892137072) (lf 1564851) (lf 1564851)) (node (lf 8120967193) (lf 8191345248612301635616) (lf 8120967193) (lf 8120967193)) (lf 70927023841377))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938201) (lf 8855446047466539712540) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 16577331248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123710025212113)) (node (node (lf 113811198828687) (lf 3391859) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318121824393) (lf 1080973873275338796) (lf 97318121824393) (lf 97318121824393)) (node (lf 118210990497927) (lf 140746616209416) (lf 118210990497927) (lf 118210990497927)) (lf 7584145455)) (node (node (lf 1253401) (lf 109962840899630) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 9298167921729048674362) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085524113) (lf 114358739402766) (lf 123709085524113) (lf 123709085524113)) (lf 1153058410315284664)) (node (node (lf 846764701413228684) (lf 6641602569237720039448) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3825541145) (lf 1112473779751305228) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 8191291207615796346916) (lf 14698569883) (lf 14698569883)) (lf 70926084087873))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 15235063971) (lf 9371909846634584522782) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 14764703795) (lf 12819325087) (lf 12819325087)) (lf 15504023779)) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 15772016813) (lf 7084360467899201519662) (lf 15772016813) (lf 15772016813)) (node (lf 14027399305) (lf 7305631306099873546252) (lf 14027399305) (lf 14027399305)) (lf 17248952529)) (node (node (lf 101165338640520) (lf 1135012668878323776) (lf 101165338640520) (lf 101165338640520)) (node (lf 8855301943827497320592) (lf 9298276011418640646208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 981902380739747986) (lf 8117414153830718210074) (lf 981902380739747986) (lf 981902380739747986)) (lf 70926889361469)) (node (node (lf 86441664369572614550798358) (lf 8265006119719660945432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 806232303759261710) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 120958090969136) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9482770506747171569856))) (node (node (node (lf 92919001325703) (lf 3227975) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413531813) (lf 9298023796645367906344) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 5682236760618164142088) (lf 106115691421873) (lf 106115691421873)) (lf 1108012517094375590)) (node (node (lf 1204243) (lf 954846693550620696) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 8855446057362144362542) (lf 11879686309) (lf 11879686309)) (node (lf 1810637) (lf 8117414146134136815628) (lf 1810637) (lf 1810637)) (lf 1859795)) (node (node (lf 981886983952621714) (lf 1117024658647875696) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 1144052857240010876) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 8117306070738196004896) (lf 118211661586583) (lf 118211661586583)) (lf 1139548161054572732)) (node (node (lf 8191210140627843104918) (lf 9371909843336049639448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 999897533902471194) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195679) (lf 140750776959046) (lf 123710025195679) (lf 123710025195679)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209176) (lf 6862999529118679597084) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021021) (lf 999897534573559844) (lf 139100906021021) (lf 139100906021021)) (lf 53332689952801)) (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503515783) (lf 8264952087519248678956) (lf 15503515783) (lf 15503515783)) (node (lf 14295834757) (lf 90169080578056) (lf 14295834757) (lf 14295834757)) (lf 1117019166727536808)) (node (node (lf 5838725143) (lf 837764098355052588) (lf 5838725143) (lf 5838725143)) (node (lf 11745419407) (lf 8486466143189543338036) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 7305631307199385174030) (lf 1712209) (lf 1712209)) (lf 974951)) (node (node (lf 6241624093) (lf 9371648634557661675544) (lf 6241624093) (lf 6241624093)) (node (lf 1564823) (lf 806229004821676040) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 140748226822176) (lf 1794139) (lf 1794139)) (lf 70927023808577))) (node (node (node (lf 1351813) (lf 3457321) (lf 1351813) (lf 1351813)) (node (lf 106113677861009) (lf 9372026939125384740892) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 12617441340) (lf 4362592315) (lf 4362592315)) (lf 123710025113761)) (node (node (lf 927837191354318991) (lf 3375481) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318121808009) (lf 8265096202707324796972) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177416278150) (lf 8190993956846249820172) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8523702319)) (node (node (lf 2214797321) (lf 1116988374764159022) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333678120) (lf 1080973874617516096) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8265082710607389065360) (lf 8117288053041151606810) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114833147)) (node (node (lf 990895282853224588) (lf 7895981166252251250712) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416622745) (lf 936847138179645452) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 9445723847825856102436) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002353))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 24741763391523) (lf 6641611585233067819048) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325151) (lf 14899634270) (lf 17114325151) (lf 17114325151)) (lf 1053968771944571042)) (node (node (lf 114909770817677) (lf 95667175841838) (lf 114909770817677) (lf 114909770817677)) (node (lf 15772115119) (lf 9297969756748374245422) (lf 15772115119) (lf 15772115119)) (node (lf 876635) (lf 87970325725196) (lf 876635) (lf 876635)) (lf 140753663295664)) (node (node (lf 17044376608787) (lf 123158725263456) (lf 17044376608787) (lf 17044376608787)) (node (lf 434227) (lf 1008923977697722454) (lf 434227) (lf 434227)) (node (lf 7852499029) (lf 108861986488346) (lf 7852499029) (lf 7852499029)) (lf 14020102025499227422780)) (node (node (lf 122606352326811) (lf 963880281621315608) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 999897533097164814) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 8117459208518689669180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162371))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113757855906) (lf 1080973873006903336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 6051225685288554807304) (lf 106115557171377) (lf 106115557171377)) (lf 16712081639)) (node (node (lf 14161207443) (lf 1116976280136253464) (lf 14161207443) (lf 14161207443)) (node (lf 11611185293) (lf 9150620984139798331438) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 108861046964236) (lf 5436465223) (lf 5436465223)) (lf 8389599349)) (node (node (lf 33537319477275) (lf 1144050654458658936) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 8855446079352376918102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 7674638256163890004000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8523833439)) (node (node (lf 1318945) (lf 9298167903037351002136) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 1153057304628690970) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 140751448047696) (lf 140202699579551) (lf 140202699579551)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p29623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2745c5a91d153c3602a803501860202785c88d106321a44184e6d8e5239b2784c7571be53c1e232821a9e0b140c6f74f038a0237d275ec5031d793c060f681b69dff13cc322853e9dfb037c27a8e549df716d40b94ef984b60baa77bc4f30c8a3bae269853e9d9b00ec7754ddd85fe39726aec25505c506360c68cd78a2234c2537c1a31d9a0272432c8cb10c929ae53783eb14d513661e28490831b378426c8ddd018a140c27e8cd702f2063427a809d003202ec0f281db030a14346ae418d831a076c0c28d5a831b05e40628ee5017637ac00f8019031a02746ad8ecd89ca05c266bc4d919ae07944334ebd8a1a37b266bc86709b2377427e80c50a0637bc27a8ef70c7e335c2a184670dae37da6eecde110ce13642818ef31bde034c27e81e50c7e3b3405d80bf1daa232c020830d0fda211419e8461049a04dc67f8cab005201ba6c3c01b02e9136626c88678a1a37d2423c4ed05d51fbe1538ce089b3140c27e886709b205e43f78d871bba032427a809d003205ec05d81ed1aa91fbe26c81911b1d13666f088671df207040f68d8f1abe11942818ef709ba13646f780c91ca236c43f78cab00aa00d470d8e1f061a0b4c19e8845119620740b280f700491fbe26e84d9005a0a9c1a08845108e232c45e881d0fde3af2728c2ff1ca13b8612a8ee09df3140c4338ef71b1e119466b4ef785da0bbc6d88def0192394266bc50319ad33d62da817699af13f46f780c9017602fc00c830d1c3e0cf442288cb10ca104c17f83731b61219e4338cd71b0e063c67a4cd78336064466b48679bc2219c0e08cff1de6363c232850309ba02543ff87f9114e232c425882b067a08546f7830d028e32ac77ac055019e386a433c8671de70bcc67f486789fa3b3446588451b1e119419e830d018201546558cff1d9a232c4228341054e13f419e830d0182008400c82a109ba02546d887ff114e219c209836f1de319ac1414eef90d22002776c021017939ce26e84d91ce53bae17f80a2905f22bc41748979196225a774c13f04293b9e02e857e9dcb0314768801901753b8e31885289dc30bfc13e4edf8b52181a76ec5a90c72181a76dc7110ee53b6602a80c301753b5e27c803d0cd612a276ac055019602ea766ccff09fa13743fc8ecd012a01540ca80bb0196363a769c5b502e13b4627d80c51d9f06c404e4ecd8ff232ac67f8ecb8052024a764c52906823b1e753888a9d8b1ca4392860a9d871ca439286009d8307c422e80c09d7f09540124ebd82ca002c0384ebb8366093a75cc02900e13ade1ed8172904322bc4104eb58072020a759c05b099212fa758c9e90b2e2dd2757c2fd1d5b09541404eab88fa12341d44ea986da0dac0124d978c4618c46cb4ea7914e212a752c1e50c053a8e446889d0a4213642e14ea1811200bc0c780909d3f020403f83c902a9078e0f081e307513a7601c84a89d3713e40514e99807e12aa304c3c902b1181630484e90c093a5e27584ed0c053a56096857c9ccf1c9422c8e668f171c943c54e93883a1d143b94e9186ce0efc1c04e8f80de200e40188c90fd53a361c9838f03f93a2e31d85dc9d13024c743c5211d0b2004434888c9d07114c2494e8180e239fe45e87ee9c7f1c8c71f4e7d879a38fa73dc5a703aa059273cc39f092d39de11e84949ceb08e424a4e7381f60592738c1651cdf38943fb4e6d8a9615fa735c877117a201a719c89f1192220a427c8c3109d217646b885c90770aac1c58e331075214e0cf8cce8fcf1f9c42948b38e4a1cfc3c3483f916620fa1c2c367070907e642688c083eb07d41cf81f8998b061c6624e69842e22d63fc88cb105521be3f3886e8fd31fa445a86e2909b23444264e678e961e2a42ac7e910aa0e2a41ec8c31079399638b83829cc71c9422e878c9cc30da4392874b0df90dfe1b3837e87070d9c1c143d38e760d861b083d29cbf1cfc3c44e5d84aa0b9240ac3c91029396e4e185911379205609481568ef322bc40a47758b5e05c21bec36706f91b9e3bc86e70ee9283e5078a6907ea29b272cc7290252152c2be4e578e221dda24cc44108e711cc1c58e3310d5056e37386f30ad1054e0ad839302a5125624c838f092929c653c8a710f3a29d25c6cb4b171a1ecc5c84b9596a22e543cc8b969cab06c4729c03d0139394601d8e1e88f7122c23d83a89c2b00f470a49fd807a13e404f49ef93de0e7c3c649f5860a027a4f7c7250afa1bcc3c349ed93da27bc4fa858513f927b64f589f10b0e27b24f5c58b0b2227aa727c03105e2024c19d8e4d8ff2232c4224e19817602f4040807f0262116c1e48e189c971ff444dc8af113520e645388389c930c3c71e4e478a2e150270ec0311c3a024e04480929c8b038471d4e43854e390602480709c7f1c2439b4e3d811602a271dc2fb1c3d38e618c80bc9c6f008400e8e35859a0202439c8c910e538ce46b88549c6304fc10b4e21803a3882717c04f015138b616380809c571fdc714c8c91005389e0a683a89c4b232440d4e23903a232c4024e2189e212a270fc4f5013d387613788358ff622f441a4e1b8a2e02f22a3c4e709d614fa2a2c54509c6151a70cc727052a0ea270bc4590e960f9a70ac4f90951384e1e2823502a93846221820b08e5383e14e867684d30eac1af826907fe0dd2706c1290af9382e16582b9075138261d583eb08d9) (ReplayFast.packedGroup 6 0x3d5a7f9c5ef114621e27f8c8730fd53fbe264805b00fd3fb607d818702c904be1d4812b025e00927f5ce29014d3fa64108809014d3f9e40280a69fcb0a9c0168fe38086050c0364fe18c1e170a26ec03304e6137408a4fdf8ac204527eec05b00493f6e06b8fc49fb3129c03f8fd79cb212f24e7c56f139d3f5601682a700e13f4e402881d1fa303ec0b24fcf8ade1fac43984b29f9b138c04e4fcb818a3e427e4c8950b85394e27c8e529f8f03747e2c2fb13f93f0e0218e489f83038c16683589f7f0c6405f48d990c62362336c01d05c91996332866d0df93ef60a682b69f53016c7d44fb99c4a16947dc81649f77067404a4fb9802a20620b3c5a501f6059a7cbc4791f2d3ede0148090917b169c45e4fb586320d627d9c043014d3ec6021806e9f5f010c71e4f8f89d60b927b0c51b00c2030274acf6d1cf700bc0494e718126000471e4e19809e38262b784b293df075445782c98016029a15bc2b705920ea24f5c04f0965237628d80610175235e02188d18fee38a471e48cf861e02aa465c4f71d3923261878e2e876f00a41db484b8a3a212a461c0551c3122f60178e70917713fc7c748b989fe148a45bc2f71f5d22be0468e7a91571c944f747318b2e27aa38dc71b0e611e0638e878082cf02340b344b1893612c225ac49b0969059604681648157022c055437586be0dd2056c08b0159029e04580a68967126c2594871887e3822048c089012102560448094812f022404b48698a3a3d82431c87110c52106438884090b3230c42c438b91860e2a3f2c8690fc9208e4348822902f21a440b480d90d2203242bc8cb10ad005e46580169067232c41948a791a222da44fc8d1119d217e468885e904b235c4124893914e2372448c8af1125048645e81208fc722f43f14881917a224243bc8bd10ed206646488188fbf23243ef487f919222aa43ec8c9113d1b8e45d86e290b322e437144e19102138242bc87f09c1206643e84e0871721641c547e190ae0e2a090c8190241005e3f080168fcb1f9400b47e38fc6005a3efc7df002d38be285808b1c5d39f63918e7c9cbf154c74a4e0f8e4a397a3c3c7250f0d1e3e392878e8f131c943c4478d8e4a1e32081c36d02051cde391873687030d9c1c047078e4e383a33bc7270ced09a638382689c1b1ca4706457b8e5215ea2c1c7290b0515f6394857c8b031ca42c04f198a2e3c627d7c0d10632076c05f84eb1cb93eb60688e3980c2146c71c48ad915a228e45788a29ce302240c180fb1ce2025a7d5c02305b205d27d4c4c901013e9e16082809ebb024c3fcc7f911963d727d2c03f09ee159c33684ac9efb16b47be4fa381c63e8602d84c9007238d27cfc4d51d393e7627184e90bb1122606881db0eea092c00f80fd08f2122405c831b075122c645388b09f37198c33386fc87cf0bdc18c825505c6397427586ad07ce02fa7ccc77d0d8d3a9628e85a90c763a927cbc4891d9d02a6027808b09361fb4402887500de01c405380a90966046c2248289076d3b3e02b8ece9f1f02247c74f9581ae3e52767c059075120ee06e84fb1d9d0ede75c806f076e20ea72ac4f701ba39527c4c02b1f113e5627d81b11f2700d404e4f8f80523e3a3fac8690fe93e4627b8e549f1f0244400c80110d222342914f8d834e1dd27c5c7f911961fb47c4c14300dd021e1668085810a00640434f8780923ae27c2c1470c4e087a7c1c0491e990a1e16283a884ff0a1c00e827e9f0315342dd4f7f83d20ea27bec5ab0df93af62848ebc9ef70b3c1d4485b871621c442d481d919620727bcc3c309213be63558ef89eef0ea402f831f01813dd635186a10cae19da7b9c7330fb93dc627884a69ec316d40f68f609edf1fb47b6c8cb0ff13dae0158e409ed301247b3c02b1e993d9601f84a89c2f0da470b4f638b5217627b0c1711527007c05d4a918e921e2a545ca9115161e745494e4d9c9a0cf27afc32107513d763f6806e9eb71ca402e85809eab11447aa81fa87cf0da422b83e69eb325644a9879d12a93d5e1b483e69eab0e4c248457f8e5215fa10ac82f04293d4e16b84ee9037206c08788c9101d3d46232833c9e9f1fe446587ed1e9b051c0374f4b8d5a1bf20c6c50903193d2617f89fc9e8f0bfc7a2c25505d13d0e0cd819f1a053d0609b810e9e7f152c37e4f3d81ee04dc0864f3b8dd61dca79cc735075122de45b86e29e6f030400f81769e6b0084140418d831a3782799c5610b853cc60928e9e9e5f071c794c61b1c613c162e18867912e221226ec6610ab212b20c6c18d09ba3c247828f291bee18f44334f2d8fda204646588109e53063426e8f051e123ca46fb4f2b826e0932794c4fd1e471b5c2788f229e4f0e7c24844dd89ba219a792c7fd105e087a791c4d10a793c8601f84ac9dd7036c7754cd78282043a26ec4dd19ad3c063008729026215fa409c8bd1025137627e8f050c6e13cc26e80c909a214fa773c14300eb00ac03a44dd89fa3c140c687530c6e13cc2d485d709ba16a431b81e501a6212e76286031dce02ea26ecef3031a1d4c782863709e616a42eb85dd02f213f426e8d8f19fe119404a87ff114e212c19e830d1e0231242d486370c060304773c54b1dcd3c7e12a82829e3b1aac2774f1b8d5a3c5278cc055019e02ea78bc4ef1e2b1aac37e4f138dae14f2788c81b119220a2787c0550186)) (q (ReplayFast.packedGroup 6 0x12661958289093145fe28280aaa2fb013c28580aca2f7185c293c5010a4d431638190c48fcf1f9c46a51798c2e34ea8bbc4ed09ca028c00e82e8a2e345c419e51758a0a148a8b9c063097d45c674a8844a2df019c75450eb8ade2c5e1b98b1697030cf40c68ea721d52df607d818516f12dee19e90e11c5d2de681a89ed9c4622ba398c9ed0e622de42c6858916f92de65bd859317011cc62ca87310b1e2de28b6cbe31c5e311a8b5c56f19e145a62b0915c9fd7010c7f587f6a2cf07042b585f2a2cb07043015163859205928b0c1c10499457e01a80d700fd45760ce913322b7392c2e151599d0e3a828abc5a10a02215a8aac04f0969178630b85208bb7176c27285e0a2a7188c29050a782f6429a8a8c3e107ca1e2289ecf6d1c5244f4048514f89ea15028a6c5170a7d452e3be85f0a2930c642418356a28f16d40ef8602918700e426488c29fb300e47ec4fed8b4a3fb28a2c5611fc1450e0ed80baa2833a14292513f8052010c7d780a71d7201bc2248119064e0a241db513d8002029a89dc4e709ca0f6c0ba913980460ba289bc885226b3db4899c02f033a0242854c04909653f3609f817b01f6043c4078e291c4a42a2787c0351f9a3c3a3a1c3db02e90a5e0128ea9052e0ea23a0c7410e8613ba898c229016607ea897c4f709dd44b627d81b10bb144ae37b83a30aee19da7abc44d1ead44a6030851b01791efe3df845d1c1d449e221846ea24b13c474e5123885a3a42890c5050a4643dc71e4fa78a26132c25284a70cf2006425f48b7807e09543358fa687cf22dc1f3511fa1e222e288ec3050145446e0cb90ef21e9446622f878e93eb00ec4fa511789d63a5c300845f0f11214641f88508913069c24451158b5243b2889c1a7222316bc2ec510fa2163a1487a510d9dde3a8a885c0292213065c0485107a1e61482882c5af02e9440e7f587ea8d371c8c34d50a1805e060c07d80910fee1fec4398813096642842c6810ea20314740f280baa1ff00fc33584aca1f73db487d88850a4143f62b286fca1f701243fb87fb10e639fc259858d00dd43e60a1810ea1ef20344464fe781f63f9a87ac62b0a4143ce3fa888ca0d700a483550f190ee221a877ce850121219e43385c8a1db147430150eb9116148a874c8b921cf3a1404950e58b4a215a871c33b0156438671488428cb7196c32b8025098212fc28c8e5ea1bf146425f50dd8b6a07ea86dc4a7097a15942be50d9898e3b5a86bc02d20f1434e06390d2a1ab0a841aa50d385f6434a0f7c1ef0175434e18c809f017a139c01082e4a15b16cc85650cf809e433a868c511014d433e28580a689c321dc27050cd901a414a84cc1472131432e00f8174a19315e474f48c38a36016c25f88c30979423e01a908e9c93144472450c789f606ac04e50c5875e1c6a860d0c1021d430e2ee85d90e221d0437e50c1801601ba85fc0fb20d91d2e3a584590f113f6602a84c90a363f6276cc51d03da3b6285ec7e12177227c3ad50b9912221e285bc54b0ad142d60e7861520b9426e01e84f9213542ce44b8ff8a1633fe4829880d113942be7be86fd215b1ab427750ab8d8a22c440550a9808639ca853c02b00863d343f687eb103a38a47394f319e6201fa852cf0f0b523d4a851c4d51dad42862c284b2a13f070c7d9509d8356424a84dc0c721194266021905e9f4303647d0509789f23b3284ac1ab007a13e4849c2fb01452d862b78b60a12300f427c908f81b2423617d809e9fcf023424d804f0386005c7f3508b826216027bdc2bb1ef53f267128fc8a113143440c5087902e22727afc31f1ebd42162c48216a10707bc0f883a8a10319ac74c507f8aa615fa7fcc6151ff141f67b6907b805e024275fc0611d7d41e67c180491f9f141c7e750778b52175a83acf6d1f6d15d62ba8556a0e715cc2ab50478052411c7c15071a04e1bf2837c38f03ed41b60e385a702c941ae0c7900ba0163d32834c05d00be0ea27bfc1eb1efd419e2d281c302ca419678882169e9f010c7a74fe98b4a070c7f48164a0c700841414cd78ac2335a830c1c1014d417e0e7861b20bb414c82dc21720b320bc404505780ca0ea2829c50f20a539ce0e18e73014d415607d810ea0a7073c0535051827e413e0a988f4a09b013c28581c302fa412e0538e2b012141260a38fb0a08f1fb4822cf6d1d41410e73f8f4ca08300d406b809ca07f1de43fe503d8cea130281dc813103d40e6178809284b7096c32f501f8e1e407a043c0e3010d40de1768eaca06b143c0ea80aa9dab079428e8ed4a067096401250318e2e0e12817c0fb030622ba816c02301ee09f41b78112a057013c285819d005e02443fb8e291c9140a643b8898a04f16e41f28174a04b3f0c401806ca0471fac810ce291f8540262879008a03f0f0439b501d80460a0280cc2f1054e40627b7cecb1ede3ae27c5cf8b1d95406e0068e1ca0333b2c80bc7fb1cfe3b9a80ac1db0181404e02187f8a02316dc37e500f83063f42806c0490ff300a40ce81430ff20242805cf6f012140260ea80a6a00f38ac71750059eda025a7f7c0391fdd0e061de87190701400e7158096a0031f743ed873f8e7e1e3a7ffc4590e961e3a7fec54b0af93a061538e811f8714447e14e81808600ac74088069ff70ef41c04ff98b42170a713c14f1c4d3f862d08fe09fef3bbc0484ff588aa) (ReplayFast.packedGroup 6 0x3d963358f64a59f21ec3fa8f88a59b126c2d0850710314b2e33084a4a59339fc4439152a58f012470452c5a4b21fea961c5c30a02474e44d91d2a58343cc773510d8c46443295fc0d123d54436899819d0ac2443295ec0390992129a835c04320d5444627d9110a577187c290522f839e143c30a85a1245d4ae628290f4a56f14542a152b58fee4ace7148e48a563010c957d25b1c914ab62a5857aa55713c402a8f190072134c8a6822b845601fa844c5a121114aa61788096a0bb073c82e52478a2a491a953c0810d163e7a8bec30f22f938fe07d917c83f338fc0fc90c49c13141c70452a58c92037c2a152a3833a066c652475d8e761d72950c183030e342294fc7191d214a76380929b87721c6a94cc289055538fe381837486ff1c4c1bf47cb8f960f1c71f52978306345a94ac1b325213fae2828feb1f6d48d62889234a06b43dc81a4835906a09c2949c63b04914a463b685dc8f031cf43c0528f809601341c5470f87821c3c1bf4e839cfe01b23e2c3c70f8a3a0a946c6d30a5129be0ed81a314de027400f84e301754a2e0d581f49c3f036c70f5289878a0552943c29d06454a163c281e70c0d22b636488ad0bd948be91785ee901b2034454517d83aa22bc711917ca507108c24a50e18156438419e528188ce1d5c3dc527f82f23cca93ec197012949ee18090de9ea30bbc7a85279836a494293bc1ab014549d617981a1012940e60189038a4e73f0c938ce29110646da3a1c5af0e8549be3b786fca4c716a428a92629d6f16bc0d68eb6a4db034c77f526b87523d7c1ea82e2a4d30f6c0b74ac9854e0cea022c0451591499e0308024a4cb0ddc162827ca4c718dc303526181a6453292fc13f054e01b292ecfc3061e495a92dc80724b339fc7c451a58a1e469292bd0e10675494601d9250a4ab13d406f809ca4a718ac29252518612028a927c1931c6149361e482d0a49743cc294522580924892924c3a305a1491e31f853ea44b489445c5245877e0df2921c141042d484e82285248d87018444592131162137c3615235a46a38f2920c3e105c53c3e02a8f0f044202e291fc137043d48f682285228393012c0e480a6a207440c037523b838204dc124495b8ac2256a91cc0431ecd41168228884a46f1e945a04f3580323cd291ac80b11621b1a71dc0e7006a38ea919c513099a48c602d84bea45f22a440680a6a45b01cc915cf2d021948a61719227804605d2912d0f300e1488e45c90f31f0d48864438e7f1ecd387e01a8e1ea43f05dc01182e29d77120c75d521d89f606ac7c941d981fa07640b8521b877a0df2783c1991e0d397617e8e5ca4330acc129827ca42f147405d5215a28244ca909c51b1116220c458887d0be217b40e0856b0182130c186866f0d9148463088526a41f00e4255520d87b60b9a4f5c50b13d5434e3188147237d3d962788f649f1f140c291466d818e0c64336809f003200747c780bc8cdb0c6427184e70cda434a1a0c4650681482e06780551e623c62866ce19009e433443d4ff3809215bc7f984b2a41316940c08164a40f00d41808e1ea40b065404b516589e2131425249eb90e638a402789eb014e15ac8b2520384aa0f6c17444b5809212d2900c6370a7d47fe85686fca3fb11ac8ea51fb8d56430a126c0bb049a017402f8eaaa3f3152c8fbc1310af947d627884c5094d47ce03f84bd02523a7a7fbc5c51fee22728f8c0e90a89155e0808556a3df1c442b451c58c62051c8e28528a3db03148f5c1e511b947a6737809088ff11fc1a951e791ba17e44af515ba2b602528f2c4c71ec9478e2fc89e0a3c313d47c9503d805246fa032c0652079415e0319056a3a313e425351cfa3a2473a888c1ab2221182603d8608a3bf07b40bb51dd86e60bbc50851db8336063c6c551d9831227ba8ebc03d09592b260238854957f2b242ca8abea3a311a48e851d58c66087a8e9c8890a4147462338d84a39f362c2358dc49d0f3a1c04851cd80863e228e5c18f032233e28e4c13f238f0dcc4c551c5a1e601d28e1c0610a3612f28e0c2411f2146fe0218505237b441c03751b18a0646c28ddc09323733db444291b78a061b4c2914a4b8086292a8dac4f7095946ce27f91b18c6214828d7c023050546b61f68944a35713dc01c84aca353142c4f551a78a0a14828d2c1d51f65468e17f809ea343066c8cfc2f5012d467627b84a4a337145c05d51998ba21c443b850df89f606d40514aa58afe437c2be43f9880a102c1fc8b049427284c54b8a1107d6285254bca1307de0fd454c45e18a021782509ca13152e10045525191976a2f140ea8bb2a2d70da41b3919096c7460c5b14f73a30633ca7aed16b19d52cee3b58f72954f06cc21b4a4d949a2abc55183eb154d29365268aa507ee2a62526c3f108062a5a525c0291eb907f609281fc9493292c526858b1491049e59d8b410b162ce2091c127024600928cbc5051c7946562828e8f80863a3c71e519397b2010c5d045db83661db42ed51918366121c3b6843493df3894714850f13dd2086410888892930dcc4a4518f8086013c636518d825a00928c5c57b13c9462612a80370505461e0248f88a30b1c641c15183a306371417a8da6a3070bcc1788daa96c733e4495c2ef19cd249e49389250b1624aa4f2cb63230227842c589e4a303163c2c68b6896c72d7c4ef859716c5))) (q (q (ReplayFast.packedGroup 6 0x4552913c3db241a0b8c2769226a793197427752ff89e64bfa9bec36726f94f1e0d68774a78b0c647b053c3890a0d4a9e0c79303f14efe28288851106221c7b68e291cfe3edc7d982011f613d663bd8f590f3e1e944b853bd891e1b647e053bb8db20d62997d32f11054ee61b4836b05d54ede2cf8176a76b0b0436c835a857b0c0c15e53b381a24ec618c93309d231c5c74853af80b6130212dc67304b54eb632284f30bb9399e7338434a757066c6f151038086440a2e0c5a10b814ea67148e7f227d4e9e20c8174a74b13a42728540a7470be41a853a18b5227aa9cfc63f0a894e7639187250fb54e6e28290e6a733077c0d283db1df50ede28880430fee1fec7148e7f014e38f41db806ea72f1b740749392a72b40440bb53938c9215129c8c80710ee38621dbc11908920c441db538f80c212f29c6c9e311ea14ec4f04f4b8b5e06b42ee4f1389e6190c7894ef985d63be47a5507789e618dc83b5085858e3aba2c2c58521094b7630a92dca71701540658e2c831306240be8d8aa713069c9a85343834e16bc9a14f7f9efe3d828f4c16d004941b60be91e920d94e1e235821ea70b095c01253838b5e05da836c17d20d94e061788db0a6ff060c642920383b6480a9bec3bb07514b9e4008e7a9c5b00dc7164a6fa5ce29ba997c50d265d4dee0a18187021d4de628e81e50181480e90183db034a13b40b953778ad6070499052e78032006c06281db03464b9a9bad0f11c114dce39487250c094dc67bd8e27010921fe43f86c6a6df1f04707536d83b63e329b5c88722f54da63b687dca6cf002c7a6513b828244ea424c82f10914d968838f828013002484453638ed6175a756c03b05fe3ab29b0c58909610dde12a82fd06ee0a12980c5a126014d7e228842309213b1e20181f8953703f40124571871e0552141c36706d60a0a231c62b1ba90b0e0019208856709dc1de842906f907462918ec7067504e61b98a9a8243118c0e8821b020e087207cc2c305660ea2028c0f900a204e42b88120a6bb15bc2f7535b824a0ea29acc0bd09d6147401282eb017205b6095816ca68b146c9a24a938a3a07b454981769fa305ec7e840af8b4a02ba9abc30d22514b4e41c8e7f25a54d560098114815f06042e1409d803e13ec0d58775015e027293bc12501fa1dd215ac4fb24ed0a1e15a8286a2ef03f40bb513b8322087a40dc13f217e05ec07d881a8bdf071c2d385ee9b0f0c041ed81a9227645dc6c380a2a6a706ac9a8c5af02e54cbe046932ea69f430c2774457835a05ca0b6c45702da07da9a6c87f0d8934fe0c1818f033a34fa80ec01b20394d2e0ca81a11b2107be02e81eea69316940c585c4a68f120c21d53458e4e1ca403084c2a687076c0b94d89833a066c6c453418906123c6f450e7a1ce148a99fc72709854cf60cb8ff8a6771404997c5a710310af615e932e9acb16942d08d64a6730db41b48174a66f069c0ed8a930ee940462dc90109feb0ba47fa82e4a66b060c04845278c3e149a999d14101214cc628e81e5017d4cbe1bb827ea19b1ca409883a89f3310cc0b4843a8d371c9c34d487f90fe220a377c50d1f311afe26d86be856f038c15b44998762126232dc6ef0cb53f9e2858fe69ce705ec7394fe983023fa2833c18120cd3ee60468fb8909723744254e718a0a39c27f9c5071fe52a5e28590cc87f30fe454b523189fe43d271ac4d71c690ebe02d923083f30ebc0fc52a589ea4a92942c641250938662858e18a40b00a49024fcd80563f321f3c0d107cd3e9e2788fa6a263116c89852ab89e24b5293cc0e52555486601b921894df031453751558a1645523c0c4470f01480e17e9202a40f036c90345db8c8e176a45bc2f7116d059e0c381669d83147476051d789f649e28e8c03d23a1461627c91d684b71aac12d5123877e4612389c7132245397e0948e6c93031ca472f497f8efa25664bf89590f562602996c513099a1502995c5af034e1772994c1dd1d6d4c9e2278322a64b0eec24b5323910a469e31891a6a63b039498e53218b4217ba98fc1c102ed38ce35c85f08d7f168430886b30d7e484471985f09c6b039c71a531d8a26133477f531b8286043298cc7790fe23e2298bc5a90c76176298ac813105927d627c89f4a62718ac2e14e9b807a3a6a988c13f02194c3e0148f8aa61b132474e512589a64492918c4c909f200d406d923101021a0496a530b8c8614f2984c4ff096948c628992309f7b16bc0d685de856f0adc03f8fbd01010ade02c80571c4e0adc0425307a5fa043a982c5a122b94c0e005882b1022043a980c61b0ade141c2f752ff8c6e150a97ec00b1c914bee1878e4e8e171cdc374870b0cee1a7297cc0e709ae0b3404286db007213c489292f51ee24b5438a80591eea4bde1e687369d0b494c742927ca5eb00e426a8e34a5e714148a95045a08a46c2978c63124854bbe28984bc90434aec41090bea5db0c3c5bc51f381b600d402d8513099a47ca975d2b311054ba628c84eea3c3036c8f052e782e213a405d4045808a21ac23752e5861a3eba971c04321a14b8628086110a414aee28092baa5bf010c82952dd8b42171296dc0d51c714b662d784eea17f05ec85f410b8216273296bcea30fea205c860505582f6415296ac513098a1502969c06d001a09ba7b2c4d11ec94b4627f802921f6024a86ac30d21a9) (ReplayFast.packedGroup 6 0x1fdc5fd90dd02f2024404a802700620bb47ee8d7318314cee1b4836d27053116714850506d20db499d80a720a60704a238c4499eb0da41b68bfb19ea317a910d45521224882622cbf119ea3112910d4611c525134a2b850524422eac02193f71f654886a2a94610a0a0dac1b6922128c6010401e8024a8c738a41b5836906da029c71e81c1061a211e4238176a443515c5cf804324424ae2a30d44d0fd6220ca3092b924722eaaa30d09128a94fe601993f8a8bf0c1c0dd544da8aa515ca28945d289a2e7aa2ec4fb211d5156a2b8505176a4ce486e817928ba38a40538fb328a9517641492f0a8b3220c29054578a0a515ca2c8bc3286b50d444192b8a8b700d47ee545998b2141407d90a71fd22eb402780351fba311aa2bcbcb09f6429c8478baca8ab2e7499dc041267550d67148e2505914ce60e0836906da2ecc5da81cf02ee16d45e250dd872e0e6c1b4836d02de437499c53f7a0a6070495dc36906da2fd467a8c54a3c7070c10b50d585ee35ca778c36b06ce3bc2836c0290a0a1fdc3fd8f6d1c5239fc44290d49ae70afc9fb4015802a304a5d3c179033a060c606944317d5005661a80cd002a2e9c6b9906d173a063c75087fd0c620504a1a506d98be03341cd838d1ae605442638631028e478c9e24d73988e147c6354c3989fe35ca5d3d09b1869005661a851f072e0e6c2f18c3903ee005406388dd174e071c6358bf0974f23745d380cd071a0e6c0a8813f11cd0056066851f06d60db45fd906d174e00540308027004941b65e5900b805241b40be800b2015005630f801517392e9e0668c6b174d30e661a92bb18724b84442889703264512a29c34508654aee066836906da16bca21817702f206ac0e0861f0a023a1c5ce813f042e20bc44492ba9d0f00bc7434c39986a033461c8bc3018e2eac30f85e30a3e0e341cd813f02a2193447d541d8c9a257a61cc0cd1756187c280836b005214844428f6d01220654a0e8c389fbb0dac1b68fdca8a306aca21544f89fe012491090f4a89b00ac8694a938b6a2a4aa25c1c119e951260d69442a88f016c99d5259a4b2221aa22c0fb1fd1510e2d79338a883015499d543f9052085a1a1c3431ec150f60f693c48fb31f743ec873528771e141d44347868e23729c7c4c726d10d1e1a38f60a3c7146c8f1938ea87318cc4fd54378ffa50d64178217286707049e254318cc6199c87e542f82ee1d2c30353698cd64da2a16c38f200148f6281923ca8570c64a13c2f9245119a60e08f2886f30de4334827ea84b00c487447b98eae11a43dc541b8e3e12d2635d09b18d5504e0f680c0a6d300fc27b84a8a6cb1dec3e950ed8b6a07b48764d77910e22e26b9c02926c91cbe181872e98d722dc6354c87890a4da2635c0cd282631ac6ba8c99208e338a635c509019a35cc643915918d535ce673850900524d94014910d21f635dc7db8093284e35caa09d41328365084a128cdf005a0bd46c59427285344346cc542785da0c6487d92291f6e060c6a05425a84a337a9b5d36b258d50960169423a1f6024aa10c02d2821506ea0d8d94a83f0f6c219541d86320be41ed82e2a7eb071c85f85a727e9506ea0990471a0d50662ac919ca82b3df427b86390bae1f642b287830df9504ea0a94129ddb0f6c90682e309d63bb2a0bc62322823eeaa0ac0cd18e6142406691591921504e0668cb0917b071c45e46358c6a1b3c29454118a124d963189364a81f14242b792c70efa21e445185eca81b16d40f681709423070490b44e189c24b1a4c3c987248a2842a05c3db037d48a62d781ad245150262d08ff2a80f1db47de54019eda22142f05279a4f25002454c8a9217d46ce7508f6d110a46caa02c19d1f76392e7259144a67700e475440158b4e071c0be80890a1a41b404880150fee3db443e933b110a17c43588526a80700c48cf46af89621abc8bd48a98bde208e41188a8a80300e4269920aa6d721dc9b553ff89ee17729fec6f30ee52d7e019819106e60432066c0cd00aa4bd2455cb6d11562d7a9fdc48327454fe61b98270a2b318c48ac483583360dcc41a809683df14740f74bb7976e2ed41d453f7806e216a9fac81d114217c29f9d2450109355e0c18d569ae7063c0cd8d72a7470c649d153dd833a4f72127c48f0c8e093a9f8c77d12e94fbe6098c15075149be3b4926e9437100c50d53eda282024a76dc4e909c63e7476d85dc831306246ac81951a814fae86e8174a74f09fc80e93a6a7d314448815241862e4902164c1c3059248229f3d3e7032a06846cc53e79b16065c6f253e5a74235b2977c05b099a4bba9f1c3a3072205529f0c37314450a5e14b829b075101ae135800b00d604329eccfe3061a0a849ec522987b648a29efc3db02ed4f760cd8de4a7b7066c6534f158b5e06cc1ed8aa702ea1da43b7802302023c5417453a18a2a18dc9d047cb9cfa1f2c12753d986a609141aa53d78ade2e1630c877d170943ee27f90fa8e1715149da86430e163dd29eac50f22053d8e31b8f62a7a7133c25e53239eda4c8a9e8c15f219d083e102820f220543568ba86cd1fc643547d753cf8316359a547c77d151d452e28885a703aa452a9e6c3cd02a9014e25980530fc14ed639387230d41216e1b3836b04f91cbe24293b488ef0c5c23b83508dc71b8c397885a86b70a841ad4743835a1d0a9e5ce2f0d6e)) (q (ReplayFast.packedGroup 6 0x207471482c8a8ab14648bac05b097e19f40404875900a21d44429174a89b134c923544789a648021dbc7f71c520eda8bad3cb22e90ede7e183b6a8470c044fe53f79ea602fa9dfd0591459480628a9200a70f077c7c653839eda45b2982c0d323d5499e1e28156a4a3140c8a951a78052025a763c1a924a128a60e190ce943f035c7294a138e1a42da3dbc7ab1d8d1ec61ba8851055d0fe650983f90f62287c1f68a208f630ffc1f98a288f431ec43d08b470f462e423d0c7a10f6e2d623d8c7b30f621e6c5a54ccb99ee061c66549578f26255a4bacf5912e946563698e4922df43dc29440bd817a116c05d5063806e418c041473d8e7a0d828b6c18b0121443e27f910ea2c318b49c345538aa604b4081511d807644722a1c5170a85447e3868736a1ab447c984508d807e0b047784fdf80c2146c25f4faf8a0a3eba7c5c2a71c9d3d1e1b5836d24cd3d060d39442841338a40b1c88322a505461048163186a0c3c282808b014a054400a8f4118b23e2c5d68f47179644cc3fb8e291fba45b27a3c36901ae13e47c9945b122605e40d78c4722da2fec61e849b100a03ec2d2885710221a947a38c2306e600cc7ef4f8b8412058c9398c349e8308240b18c35061e3d044a28bac9e8308240b18c35061e02940a880151f2a3f745e5916d005e20147b6809305da08124a2c02b028646520b1c20902a200540b1894517f63e2c7a084f710762f2c07d802f030602443fd8e7f102642342ac810f026e050c7f78baca11b4af48e68bac9e8331642b08c5902a225145fd8f8b211a2f2c89987fb102600bc0c380fb1e824352846c4f92119435610481631f163fbc5d68043128a2fec62c85a50a0a0054899915d0fee18343148e2918c6029c24791609f17082400a80e3175a010c06e8bcb128a2fec6b9c1831ae525160b1894502a23f745d6836b06da0094020801502f2068c5e58d73a58a3eda4a2c15106d60db401280410412141400a836902de510c0e081df18b2029c62f8e290c2251620b1c209014a054400a839906d60e6c1b3836d1f1635cc012806702c62fec4898bcb128a2414a21819d18b125161b3836912861bd437681a5034e30f462c877712960fc43ab8945091e318a489c4f903463e4a0b1c39907360824052815106d60db4012806702c642445e541639f160d9c1b48d7312860e641cd8209014a05441b5836d004a019c86a8c23188e013c24d8505002a00c40b187f701260bb4489930482c7022c7148e3d014e0c340b188190d4a4ee27c5c209014a054400a83990736038c8b74d738412311c052815107320dac1cd836d004a019c6b982f9187a35cc1b982f7184535ce1048505002a27f46b98bcb1846469c489c031009e0da41b38483086205e404887f71c524e0c71e420984122f8c0a8836b06da00940209441002a0e641c68367175a30d47c58c2305a200b415380710fda3db481c8bcb018a394c48981af234f0dcc61e4f8b82a20dac1b6802500c2311ca208bad1f160bb496882ff17953e2e1b58367244108260a8801506d60d9c1b68be3019a03440128061175a311c1048c2313ea2f2c014942305da0b0413e420982a20dac1b6802500c2311c0668bad005a0824176942321362f2a104c0cd02a22eb4016836b06da00940308c47002a03444fe8209179505460a88be31f1600fc01c801506d20d9c28291a7175a308c9c18faf100a3db481c8e7b1f6e30d41768179090610c29c1c36b06d20c34171830f05f230d28d3c03d17953e2e01e8bcb007e308c8d38151004e4c1404987ff0ff620e473f88131f162f6c1b9819b1f1201ae006806a9f173e2c982c2f518793e2e8d38043004e3e2a8d3c0391759054601c815117593fae308930482a300f401380151796054461a8fad188e0826a11836b06d20bb418c82e282a300f45e5803f2032308a00ac51f07320e341cd8015064a08248d38c13288203d45d693831d5200fc61182d102a20a9c7f55383a34e51045d68c132706018461c8c46a70708245e55339807e0a12910c66b0509469e5f191a7061e00528d3c209002a0c9410282ed1796304c5f186d3234d39c644288831eda38a473851a78a0a469c73880ab0ffe3db47538885067a082c29251a7900a202c7148f6d1d4e220c04a833d0422149289ecbb303864ce203cc07900ee0092890c109043d3fae0a388e8941f027c2738f468413147c00a83250412283a516c17b25e1082662283011fd60154102c399072e0dac1b4832305c508061028209040228b2102c9d7040a263a836c36906ce29664a2894d07ee255a507c01518260c941cb838d092231141cc836b06d230f4507945b00aa0c8c17182ed17c61b4c1878a58941f005423283250a3e0e641c68feb05da0bfc5074feb988a0dac1b489fd05c602c40794b81861e4482507c2d1141e308c1538bac94b311945c04a0f86d20d9c52c8a0f01322452468c0f31e91005661a8015182623445f14c45807a3aa2468c505244223440e1817d234e2e7e442913d11052346468922126462fec04a817921b923465cf804f244214141b5836905da31145fd8bad21ba35cc0bc8c2305c600c418688d10121311604785050a3e01a401480ed277e41b4290820f1f6d2e7e9108c451fd62e7c01490d29fd7311491090dd02f23a843fb8e29175a010c7f59053038233d2622d221188a) (ReplayFast.packedGroup 6 0x379c224801b004e00fc01c803d270e36ac6538cf91ab240640a193351b8a1fec73f8fb1257e34ba224c449051a379c07c851909ee310461e84b7194e132495e930d097e159c2b2865723fd12de22480f9051a379c28c85a90c7612dc69791eb03ca4de489780d10c0e0c343528dc50ef6140c8db86d310fd12de07c828d1bce18ec2d481430056146427b8c41187a14147d891030fda1fac0e08f6d1c52180c2b984b719f24cd47db8d5902f247ec97444b790763f0c6e2444981f20a346f3863b0b52146427b8c41187a007c00c804100c2016c9c3912f1a5e329c6ac85050056050c7c491030fda07047b68603266a12dc2b98cf9095206c4a3d428d8a02185c29088851eda0a3467c80f909ee178c2248d2f1fb2329c0148093187603449c7918298770a3467c80f909ee178c2248d2f1fb2329c014851b266e4cd46ac44498c2e0a3467c850101f2148444288871eda39fc2248dc51f46473465345f781c64bd2224c0f920724e3c6d5428d807a3e5441d8ed1194e371469780430c2e465207ccde101f233e401e828d1bca11246c58f9510763b446538dc51a5e01242fb8a118fd63e222fbcf95194e012495944498c62378407c8cf909fe14844418e29089205e472985f7194e03640618dc5119234ba224c5f70892329a2fbc8871cfe461c6f04449911a20c4441887d0c620a346f280f919f2378427f84491a5e51ac06180551ab24d746f38a1125e111264418e290c620a346f28de101f233e401e8a291ab2431c06c94b51b890a366f080f919f213e427f8c3f1876188c29088851106221c44688971c5221cc73f8881106217dc697804f014e465c8aa91a9023e11241468ed90ac23e2465390411b1605040c9821f0b3a170c2e483b50f561bfc2d190bc9db3378427f86230a42220c43985f71a5e45540278e29232e022c442849b1ab2169435e88568bef378427f86230a42221444b80f919f217dc6c58a6f018a356472985a524fd17de6f084ff0c4614844468831110e39fc441887d110a03e467c85f7230e329a2fbc89709f2126c06180551ca605e476c8d59011a16942e188570d4a4d746f392170a3a070427785850bfa17dc4b44ed98186394c0bc8ed9228a379a83ec4ff28b2232207ccde101f246cc6c547c1a21a379207cc0f91bc21f04653902d805243ec7db47c181f241f46f084ff0f8103e66f084ff2796329c8ed80f91eda1f0644285210c2e379c76a88751a5d03e6a5e8de12796329c01c817909fe4f740178e7b09ee16bc17681d901f234bca348de70c764e1c0ef8e8b0bb241fc9c486050ab245443e088750496092440880e300f604dc816918281f30bb401c8c41187a03349b693432306008c08083e507c2199407c8280a79705e46f08c391b1652f49ee8de1009213fc2d781d91f124b3c3f58e7f1bce38a44398887270e148c83f8ea5279634baa5ec1831ab152ee2d4912ca973426c8698d2ea96f426c69754b5809e4652a59d021110552c62829468a95f141c024900f8c2e403aa56d0791bcd2066287808b1c5220640079052a0cb42fc30f817b027e41927dcc18b0a22070c7dc87f7221200040018fe89a97352c0668d14a89b13c4072944c9fb3032c7ec54ab8992016c163866b1d6a3f5e986920f09c63f5aa54cf0d277f1a2c4b048cf83864efc46754a79c920004a52c00b19af064c66b4e2d80b638b2a2bc88528ae220aa51c1c31415209e41381d6a943148c8798fb0a37b13fc8de52d78056188c0a192d6a93f478489284d30072020403f82370d161512a4ec0db09ae1502a4dc46b1bd1401e1879006a933016402b8085279a3dd237bc03d1c891ba637b86e90ad14be6269939725f11fe602787f8a92f144c2628efea92b1914279921d89a249828eac511119d43f6235814723a9085610a8808a1b737a4319938c9e77036c90e465d826205da32cc06301fa12f409887748bbf13cc2d7851309de131432e864321b61d3432c801b00321dd425e81311ffa15f479d85de8cb3131427984a923ea1c5432c90fca1b716bc0b981750036007c09590daa2e712ec8b98ffc8cbb1314279851309de17742ec85470a7a1c443a085650dfa1dcc32e86590dba48cc7ef92679c2a03aa123c24724ce092aa49c51701a64cdaa48c0e509ae4e4e36b93929e8b37d4a028df29e330bf47a2422b81ca3c6402a822aa91f00c4049548d88ba1e22493c30b124d522e00d801f010107f622d81fca913008400e8080a90f0bc46de54858df615faa40c7b3172a2e663d98b988f371e545ca87b329011e563cd87a30f2a2d5aa41c45b06452e663d68b9a8f671ecc3cf8b98a9031e6c3c98b5297331eac5cc547f8f261e745a4547d87361bec2be5257a4ae38f2921c61b248551ee32c90c2a8f3064c85a547783aa3fb471190ce9c9744cc0ce8e4aa59f012496792c6a8eb16848b450b1a67a065c858889d000251ce7779108a8e30c0474d546f8b42185c8b4537583063a1a807d3750a4139be017900f1cde4cd2788cf11217d51b629488871cfe4732734c18f1cd23a82a35c0c3243951a630b852121e23862197c1cf0c2216842e18895113a226c7148831111202ac10d832f242141060d19040a8cf18c48838f4ca8cb0344635546390e638a49e554619eda21d277dc1bf1df54ba62da92e8a5af158496b54598da638a44419252a8af)))) (q (q (q (ReplayFast.packedGroup 6 0x388c8d250c3a58e43068149144841303ec2d2802b041141fe027905ea0cb07049ef5023860206ea7a7c4d106f13cce32a895e9e1f174c4af4ef1805650425cac19325ad288e31b810b8a2a14f2084c0fb030a043a083c109020e042a084c9910212288a582c4f5248d16e601181768b6f16e42db8f9a9547153c2a681748ec71bcc2d8948d0c0d1d7e30186050b66523239fc73f0ebe10442058b128ebf1cfc557840f15311cfe202840908022a8a370c3bd06fd11d63af86e10ec511ce38f83b1051611ca238c45d0e7d111622283d2870f11d41c3847087f710341fd8b049617145c29e47c98f921e321f6c3ed080e0ffc58547b38f362e543d98b549db30e441d181589d07016c26480391fde020472c867d275d390e4fe81b101e5149e82990f70a4d38fe27c8e1d81863e4a6f2c06122524de407a4de1805a390a6e2c0391b57132402d80829b17071c8324d5989ea5272697c4f11dd51e6e3bd879a99f31e7ca3f4ca789ee511a626c02f266931060618f0e987b07fc635447785f211da0e5c22526bd01460e58050903700ac40d4c098c7652ea489c0d712252e9e0c78ba68e7b00fc7784447888e1cf21bcc4f324010b16162837896f7145497f48c3a882230a04ec019013927d60929130825b04b483f492f802a302248dc151189902a628580a8915b143445646c38a1a1b0a487c02b2459233e01590c08f8313b486144b78e8e13ba146c8051eda40e20c4c1a324a9031e1468ca70312371448788cf0f8212dc0638de302a600ac47a80c91a5e408c7d8490f896e233c70a803d018e378c27884a70e2a15643e0828d194e495406f8179034606c492385691ab2379c015854b01f6043c4078e2910e6469469791c3258e3782467c0c709a2378a3e0c28d0286329a2efc2a7005240e470e87fb001a3a0a25bccf9031237141468ca7096e40646d544b7818e3d946f1438187020a12224d0231fc50a360638de303120a341768e1f19f23d948c1428d818e378c1468cf908920ebc6f04449818e378c278828d19f2036c7c9817924f234bc0c48dc5009e0c3c22485151bce12dc6c5814120bd12de0638de309e2036c7c9817924f212dc6974449831237140638de324f234bc1468cf9061e013c27880db1f2605e401c84d3094e3bac2e98de50892379c2b7922f1b1612de4898e3f1ab111260638de3051a33e406d84d309e215043668eeb0312371493c8d2f061e513431e8d8b1bd211ac5bd42e18c4e456a146c1891b8a031c6f192791a5e023c7b2830b051a513407294911bce37a4187877d1236398c497428d818e378c7b28dab0062362c8ed80970fee1fec7148813018e378c7b28dab006206246e292791a5e00e427884d3094e15640a093068313031c6f1828d1b1606246f082e101c203540738cf91a5e329c01490791f06379c3f687eb1eda4e848858de485c337846c582e1194e031c6f184f10db613447b285411b56145401694ac85c3031c6f18c410072134c36d8e35059a52620c4c0c71bc60b840638de3051a362c07080d501ce33e46978ca7005206246f28f4f221506261468d8b018e378c0738ca7028e0624262851309e218dc29e81530d9a1b7486d4189851a362c0638de3188230f46f3844901c203540738cf91a5e329c84c81790312177c9f34449818e378c170c6db25550a3614682e11bc10a361468cf9018e378c07484f10a261314a4b853f248e379430694751bcd0b861708ca7018e378c07484f1259e379c268924685c3031c6f18c4125f10a3606386f71bc508262b080f9210e4dea07cc6231e65031e07c82091b16031c653803900b60a3427b92bd0ab218c40a0844919f2472c0178ea11cd21fec0e0881320aa043c6ac80f70b5e05dc01282e109de4ba428d8de7039e34ba224c0f9018e329c7d0828d018e329c28182091b16371422489fd1d36030c0d58d2f119e3562224cdc505da0a3427b80f9018e329c95e85650ace310461e803900b64c34264865b1efa1b4c28186fd0412362c35684ef0a32146c6f38d2f039e20841878d5921c6431c0d583e50542409c7d5935305d63ad407e9130851b03e40638ca70412362c6f287c119f20a344428897032613248e8855900b613e46f28fe11bce146425e854b1db10a36281820921ea362a063c0c7041246c46c540c78412362c4428f6d018e3a8467c40c78892379427b80f90412362c4428f6d028e221c73f8075051a37144418e29096e27d488e80c7035634bc6ac8505213d12de4428f6d028e221c73f8075051a37146d5802d209252da224c0f90412362c4428f6d028e221c73f8075051a37148858cf9089236ac01694b8889313e485e911c851b0a9c6d584c7271e3b5c6f2910b19f108261468de50892379c280890f194e12dc67c915f1a5e08246ac81a31ca603746e294b322a508268af8d2f121e329c2248de70a020a346f282092349457e25b8cf9121e329c1468de522a3031472990bd82f24b5a7ecc88522a530ee0ed80d111b9243e1468de50892379c30880f9121e12dc67c490f8992016c6f384f92082287c06b915f1fb2356411082371a5e0754487444981f230ec653805b0a32132425e8573051a379476c84f908913b6695e930d187f1c542b44c3b851a379407c84b719f247b4697887f8056188c0a191be896f0a343e04449a21a33e2146c0f9051a) (ReplayFast.packedGroup 6 0x26a08eca7115161e643d587af1721026e48d811d0a2e1b3437a83970df60e6c04d80d30dae1e24631828b055e0794998863f0afe1d7a157cc470df60e6c62f85830efa15bc4b6428b81a6145c03093052252132c86d8c5f061a3bfc7ef91c317f6169c3be8c590cde15ac30988ac81370a2c6238c3501362f2c1cb839b07320e349f7891b023a1b3436b8c6308d639ec3ff8ea7067a0c3477a904717590a2e61a809b17960e5c1cd8399071a4fbc08e891b0d9a3d1c01386d718c611ac04987ff0ffa3a9c417833d061a3bd47b08bad0382063c77442678c2a4c820e5c0d30a2e13c429f40b589a2453204dc91b023a0324a11891b023a03244fe891b023a0324729891b023a0e340648e5109ea145c37a83970df60e6c04d8f47016a02fc16b84ef039612442498a6f0c9206c43e385bb0afe18120e5c2670732246c08e8c3528820e3416880c903960a2c5d289148517246c08e80c920d9072e13383991236047461a9441071a0b4406481cb08ce299c36b8bb1054e30a2133c6f50dda173c3bb41cb9236047461a86f50df61b5c6f48c0314de06c43b185ba816b246c08e8c350192394462283990df2026c7a3867728820e3416884f50dea1bb41cb80b503961b5c3c4877304ce0a2c5338de91806089c90e428b86d20d9c19587b11749099e133906d1749099e5308a730d8229e208ecc3504ce0472141c93b127e1e744a0426797c6246c33c9125175a246c36b94470d9a099a08ec91b0dae246c268811c84cf010c187945504ce0cf41538fc3100a3db47658c2318c62f2c233803b018e0c2442d411d823a2f8c1878399072e0c8c48d8bad072e1bd43c486cd04ce0cf423089370a762b9c6314267a042210a08ed44707320e5c191891b0d9a0dac1b4828307721b5c1758be309da139c1cb86f50f12135c1cc8323061e022c919806906ba0da41b387b7126a0214498893d1266250448888df0762456c1f5871f0516111c430883d251e0e2c1578e4904ce09844028017023a00e42538e5f12711ede187836906da036c07287b723aa23240e08c0702ee070c5f847b7900a202c7b68ea7067a1edc2358c29291e2f423dbcc01291e2ee21dcc91b288e0e641cb8323071a135c36b849701ca0214121854727710a0e48d8069288e0a0ca2c83b88f6324c41f58932877309741cc839706461bd4376838d06d20d9c36b868709261dcc1dc87b114c22b5c5708ae915d60eb43828a6c8f630da41b3884107621ec456f8ae516062c041f5870314d11ec61d8836906ce1edc57f8ae315ba0a2c1f887050f611ede1b483670f561edc6f483f115a9210652f8a630f6e29921dcc3b90656299c1878bda87730e5c37a878906d20d9c4208b59162a2d6c5998b4f14f20ee437f8a6d87ee29a614587b0908329a442086c116992106144836906ce21045888b2f075a1c141fb87b090831bfc9ba87931082231c94d4a6986d20d9c5348a6d14ea29dc1fb93c0a8b3511c01b82fd10b5511e48d868b1eca511aa2ac30f0a22495a57cc7930f2e2be2a23c399071a44941684c178df61bb42b44283806e0a0a5d2cc17054e2e92535c04f0a160c3c92b4a6786d20d9c535836906ce0fc42018a669807119c2358c02a7e3131470a4bb197624fc45d2543f835e394aa1ac1432065504601490e6929f252c1f5894ea7e3119c83653439b064d0c6c053eb8d161a24a444ccf917e1c6a662cd3f198a333c0bd8cdaa7cf1bc42b453df9192203e714880ea7bb0604a514cc5832633129eac187199140fe017903ea7971144227890ca5434a846b450338a0a528212cd03304b20a6c1715389a90e342279ac0371e6a02029bdc6250c1e343281fc19d226640fc08b490d80aa02e2484c90b121a1e4c484537587720a24157535f8f521e5c521535d80460baa9a1c6150c2235fa6cbc5af0bad357630b8d969aaf138c2728606999711440fb4a458f3a291251dca3914761e4c51e425384a60a02429c853199606746ab4ccb90a6332a546cc6b191928d627184be8a57144c2954a0d85ee35722f4c6050bd2379a429c19b030a214a504c793151917ae9f5816e8bd328242f48a310bd628f22f4c5e90bce28d2504ca0b14121794506519b80be466a99bc05f063602e2147c293051d49261e4860900f6492299ac0c311854c1e015856126f54c0e30c93f09cdf169c7374fc98b4a22bc3088fc8a5ff070c4f7943ea5f3515474152f19c4a20a492152b3898a47d42e9853ea4ff13c42a0522d89da182c74b845d0c7a1e22900d473113947ee4408598a16742cc719c1cf0b4214143158805110a22840558e3324a547b631e8f22a143131c8e85053839e417c98192429c5742849ba4b7b839e4f52425ce2b20a51efe31b85a901a607945bd933124c6212c3df90769e4b442c0cb8f2495cf2b9c57787a515e547ae01a80c3013d1b860e791d484ef09dc370428f851e0092507c2ff141d476e3a3878690cf18ac43390f49eb723747ad80baa1771c0c8628273a1762302136c02d00d90016139800504d9472e59483eb169146c628b84ee8a5714ac3518699057219da8afc51309dd456e21f8441126512e64c08025097204cc2c05143873a0e3c16851318a0a50d23b1c5150c7e079406981ef017e1d7c3b1857ea23b188c29450e382f23a6a86dc0d3228540be0149078989b3db46264e23a05e)) (q (ReplayFast.packedGroup 6 0x7ea507ca0f155e1e4c5564a0f8f3e1e645674a0395a62ac43d58ad092670bfc12a89331d592686345808092db450c7bc494183520c1c74d45fd8bfa47da49dc4c70aca4672155c45103f50a26144832b05552226068936d03b6007c05c433d88ce0bbc19e46c98efa1bbc36484df0cde17b42b593ae908f13c4252481f8b524a523c7c505014e43dc95c43d1828216721d8c6110b424b0a1c0c4f10db61e3a1bdc55925950a6e01c92f8852b0c1433642938196230a12cc3e1062e211a01dc259018e0bbc6bc825507aa337c01d82ed0cd63ab41c09184850b46940ea85a71fa509661ea8cdf04b20bb46c38d411d3605e40da8d990b4a0a146ca8d990c4603e444d888925190a166c38d411af20a1474d81b51b32348c70f8c91054e010c07d8143260e3cb4136428f9dce3cb498342858762365427c8e9b23d605e40da8c9125ae366212cc3d519be0bb412a803b04b249941424259927e095401d8d871a820c941d1839d051e0ba4171825909d61a9427384ed061a0c7c943829b01ee028c69181f302f22de42a98d9b0986182c9168d8f0ef6365402786d324690a3e1e891d71b3200ec6c38d411d36105c770921902ce0a841488293052a0a3c648881f1bba154c0158e7f09d6130c7208d8e850b19ac49f82550076304c60a83251d5a0a141bd894105d2283c35586fd05c60b1c49d8f6501e524ee93580b11275250620b8e9a87ab0bc417980c71af225041ea80372109256e0d6910487ab324417980c705e235e44a083d51b1e00fc7b28eaf1b2a0a84369922287ab09546098c1512b63c641ea803f098e47941bb8eaf09c6415c14381330979256e27391e492830bc43358d78927f1ab41ee8f18927b14542d884ee927703fc0124937926e290c3d28a38926f1e7c3da8a3c92673fec142493195e2398c5b94915817a07da488d2c720523f8246fd1b91d95235e3698a6a915b4d5c72748798c463a22430c0d90f59216e0918154908713549b4484183363a1a3d8c4850fa91eb64fe945f1ca51be627884d109511aee79880ba8d5f4e1437e45bb8406449a097c45b025d160e22d935a8a571c14201837489b71c3497b41f9a49209740fc413382664632266c54b1549128e1668fa8892f144c266853c877315bc26f84db0c2e0ee445185ed0d621aec8bd90f109610ee62b784db10f2222435742bb8576016402b9370857701fc04082bb1c4d0e6630c940e86db03ec8334067986a019c1b5c91b0072026c07384d325563dc404d80e70dda0e641c686fb059a1c2c2b44067986a0dac04d891b09e2019c84684d1092e2e842dd919306d6026c278836d18320ee407487b7259e307a1dcd04718010db61b5809b09e216ec5ec836906da144c955853d01d218345d38c01012204fc3fb87fd20ba38a4712882f183e39cc10b944b17d9019e0338bac82b318f429e4067923630d426887b109e20dac04d86f90dda0e641c6839b06d20db40ac80e9272e47c495587b70a824e9439b864500ce14ac75484a3077205d411381768773256c1dc4159923630d43d8815906d50ee662a8bdd1c462fd20acc39b072e05640fd85830772442c31387fd113615840cb836906da4cf42e1859f0b4a05dc5fb43b987360e5c0fd8ba707724cec3d68bf7214e2f7a3d6d09917a63c44797458387360e5c0fd8bd7181e392c606933b1c462faa0acc4d109e2026c1c6839b0a2a288c29e863d02b21bb41c687370c1a00c43d68bd7181a010c2c18beb0bd716948b4458397ae0e5c1cd836906da17ac2da817902ee02440e085828f5b1834018809b06d20db40a3884117ba2fa40cb910b1e4a1ff4417889b042e07043d693491fee4edc5e947ad8f5a1eac5014841828e1834420884302f205f486e8bf49087051c30685e31086070410b88291c524b8a421d2bb03862682420c5e3032e442c3fe882f042e07040e18cf48f6f18fc95b47b189e2026c3c7c4d10b751d7e1b4836d0b6a477a39ec5a10c223fda37ac8130beb03ec98345cf86e64c6a2c1c7f71c52434224bc02900622e821dccbdd181a2eac84c8c5486d705441b58bbf09a205441b58bbf09e2026c1cc8397071a0e6c2dd8bb3092e288c5e283b901ce03a45ce8bb903f64b7c89e933b100a2edc40e85a71fa10ee60a8836b01362efc27885bb092e288c5e286f90dea0e641cb86fb07364aac2a28bbd0b0619dc3c78645177207ec89e83b88b770354723449782a20dac5df84f101360da41b68497038244f45dc80e9248e4e940bb9190892f05441b58bbf09e2305c2538039173a2f0c04d8497255615042a28bbd0a2a1834a048bc4892f05441b58bbf09e2305c2538039173a2ecc02180191786026c1b4836d01d22ee42dd8193027e125c28990b5105614f425e8bc5103a17d42fc8fed02ee2ed22ddcbb9227a2ecc5ce84f1177a433c404882f092f010c04d8193027e493c85a860d02162f121dcc56f0771124e3be93f48773295452b86b514a50dae01e8e4512350d7628b80d30a8108163cd948116b502862798a2281370d7461a83b906d60d7404d82ed0dea1bb41cb838d06d20d9c48d8c2317961b5c27a82ef018e081406480a1036a06bc3b8849708650ee61b5809b05e2308a1b5c09b05da0dac1b3873d0d164ce21d8c0c913f90d7636d891a8137026c48d42af8a3a18ec0f28ede8517235c765409b8db6) (ReplayFast.packedGroup 6 0x33ba13ac451044a1242134c44f068a08fe11f84d884530c2474d42219b1207cc0cf8cda8423396c2c98597158107e66c086231afd07ce0f9818f032633da0f9cd8919a9075e02b8a9a82d70354a3241618ba6195208cc119088621520abc70504ca0dd4428832680f72dd45a183b502d62c6c03d88c5107e055c0b08abb03e60fa40fc8b7708120fc45178b3505664914542825d0512075a0fcc3bf07d20ed4389827706fe28bc542825d07de09a20f9c161157605ac58d815716ea2db40fc842b253e07ca0fcc16115762dd40b58b1b00f6230444f8b4316da1ed45bb87d70dfe37a420a8429166a28bc2df875c82c3055c5ba816b163601ec463886f1182227c45f885d16862db43da83b502c207e45bb87d71bd208445178417166a10fc1e942118b7e11d20fcc161077e0d9c3898a2f042216ec2378387149e110421f833115e62cd4542896707b210641148c0482c3101c2028b770e2628ba0abceb116d901ee5b6882516862db43da859116ba1c641df9123253e0fa403d8a85253a09e45b78abb04ea09ec19881230b16055c42d8b65045208cc2a58e5902c2355c745856880f7162c03d8b6483e716445ae407b902a01ec4b3416b96ea2d0c5b687b5218a2dd45a18b6d0b2e27a41e487030f6a0ed446088c7109a21bc1ba816b145e08442dd846f149e110421f8af3166a259c09282290c122a14132835e82d7231c4378b750b2e27a41e487b5076a05ac20e8e11070e11b44388af3149e07fc21e8b35024a213a0b5cb75076a1c0c1e488c1109a0dd4463886f0b2e27a43da8325044207fc1058967149e07e40928a85066e0cac1328b7315e62aec22d80b313ea026407881f30a2a14cc0b58f528443449c2378a4f087a110421f8221024a2bcc59a884f82d207cc0598966879310042018a2f07922dda239c5d51cad0f262c88b5d0b161754388847284f3164494e8b5d16de09e489141578b16055c5b2808100b6397a03cc3c9024601e40ab4277885609da412c59713d1179e11a84d886930f0c1a4849088e715a42a58b64883b1104236435f85aa2aea134c289166a075e16a8af282c328bc230860d03fe293c124844310be2d942f3811f0b162dd426d8791070e21b4435884f104a075c0b08b35083a106455d8b1b06be09a45b7868f0cf62a142398b7090bf1c4472f8e590a96146476f8568864f0c9c94c47e190020252222c7e110be1112501c4b70f1125fe83480c0901f4ffc0ad46b39452203c82a46b1806246822f8d0ad1e2d02ae2d08505011618ac71991570d661ac4055880d0be125d628294570a4925ce17980c692e33f0c18785112155254e01c8f708f2b03ec8be4583941e280a2a1c4e909ca14fa23cd03524211156069854287b30a442c141838a0a4fb20a7c18314c6053c642424f8c8e4a420a7ca5f029e299a0fec3d90869053e0cd8183031e35045308a7501c603340a78fef03fa2fbc5ea8bf31d7652c431d8bf883fb29d40bc819b14c20c94033845503f9053e0cd80c703fa066c0c1818f1a82298453a8179064a019c0a78e7d09ee038c0668483049e1c945ff8bd50c5e25d431d85d117f24af4a588bf2849f29d4192806703fa29840bc824e88ab031c127c03909ee135453485d1094d053e0718647049e1db4247824b029e115422d93bc88ab2fbc76785f683fb05e40cd8183031e35045308a75064a019c23c845501c6191c125824f019a13dc74581fd277911560bc8183031e35045308a7501c6033422a8d1909ee3a2c6b794b11ac24af4741930c88ab05e40cd8183031e35045308a75064a019c23c802f0f2a115223cc325090611e45f78d4b09ee00e474582b71bce1324a588d548f2b05e40cd8183031e350453a802f0c5e1e5480f82ed268e031a3cac5031d11115622a850301c618bc3ca863b1cc6038c1668fc106a21b3417693ec8f2b25cc4b887ab12a5115607189591eb218ec22a897f1bcd115607189591eb218ec3068795059a29dc2818525110a3db404982ed154e11541a84a7781c625fc5fc803909aa0ada53aca7514c2063c0c18d41033605e453c8a770c1a18ec26a93691ae235b46a486d50a022a968a0903894f3191c53bc151018e2ff453445ad89ee4af42b28567261a016c264803909d216b45368fdd0cb61bf253ac1831aa529a627b803909aa3e7c25386630cce15947be926f0bb911de23b82b694bf06745348a5e94e73a340ab48ab8ade18643be88aa94d3298c0c781831a8205e464284f30c8a135c0729491248e14fc27493ad1ae235b4459930294c729a40c18a631eca359a538cf7d269d29b63948727097529a60c18a6314c229a46b3804314da3e243f58d5f259e4f92536c183031e35045318a6114d2359c28984f30c8a525c26280e90a7a1b346a98a651a9129ae36d84d123e129a65308a6909e6063c0c18d410c8a13449308d1694d3298c533c1831acd29961878f8a94c728e4530c19d14bf023c9504a578aca295637e8f9b04b5294e27b85ab0b5a3e6c252856714a5177e17885de94a713a42768f7d0ce6197c01084be948748ec0534a3d97222e4c3d58b4a9473066c0c1818f1a8228e46a980c70286290c68b903d0c1a18bc30b8a3c9487050c0178fad1abe52bc0248d6d237a18ec3178a3d89ee35c440f8d6c947340648db88871cfe3e240248d5f271e3522511c393071e))) (q (q (ReplayFast.packedGroup 6 0x46c315851f0e3e10648478d2c8833046c36984188e3f135401a80c300aa257c32681ef1d3d106626a91d10ab213e47cf86610c5613fc9298419110a225c4088833015e345c13185c59b0e031a130c4f91a5213547cf80cd1b4e1b4c20c41c581f2046c0e28dbd09aa09848488dd684c31b4c8e8855904c1157e71488831dc5098e01982ef0abd0986464830f100a202c4088ea71ea2031c6c38d6902f600cc7f380fb022a098413188d6838b03e40e2811a8027004c9fc4419818652a20e2c0350a3e34e406180cd00aa375c27c84d51f3e1aec786851d0d1619343698e010c3e25ba07cc11b038a03e420c85c48d7b25040d480f31ca5171608d8c9f0b8a41f465189410c0f031c0cc83730c5615840a08ea3102e000a2e2c0a50dfd12c638f8721096103e608d81c5289e147c64f8c7d01f231ac65140f9823618ac27f8521110a221c44688971022220441880f88abf064441a455b838242a473590ce8437181c8668600838b36f408d9421196505263188f830a52518c3f5413b8b4642ea029c897093606042d280af104e17142ad855f0d4e1aa435e87e9114e23343ad846b22c2086c09d81490b120714029486786e6158446340f9832615840a080f90006219c2ce91610b460dcc85d46bd88ca3d4410f86bd26c124ae1b98002918f050400148c588ca44ea444c465293521e6442888d112e20cc4188ff9224209c2209c2ef06e61d5c2094827811a439208dc11b1b1d17ee3a5860a84ff43a421e809282c713fc43c411b904e222408d851f04fe058c69194b110ea366c7b688b7182a135401c80151af200c43588091018e05e4a1484f714d2129c1af814f0bf63ada460c7270e461a7a45fc66b210922260b1811b111222fc27f84d526d2361401d86d3282e366245fcd8507aa35e444fc6d32849222627f8c8907aa1b4c973416382c6337a438c4ff22a521be90d93f290d70e144a3485f8da62e0242bc9ed2011058e42b8fc502c521762b386672309215e0b180d9104f046c64847e58ca62d120b1cd851b1e0acc0b18d228b9f38a444192f282c7426c0b143bd807a49ea1adc19f07610c4e26a812380aa01fc74f8f3102460b4c48642a989f647ac28e90a482c7058c08d89fd06020bfc6488d850da635e402a80c7007a13e426a8f9f00fe02043458e9112910a96408883309b9058e08d80c31921057e18390de8237058c08d885d077a363c66f802d009201a428f8c6b01da348c43a8f6d1d963edc35882ed018e057c36686cf28c6367c3f5848506b601c20afc089005a012424d88b9244a220c446825f1c521f9486780f702be1d0c6a0416382360ef46c78cdf1b32147c6358d23226a21d208dc11b10ba0ef46c7804905f64c6401e802d1d36437c15a8179018e350407d85ce823f0614142408b811600b427f849b110a220c714887328c638bc86793092152489418886bd0626047c15488572112209a08dcd8f077a217408d84ff0a3e36646358d2328c6058a08dc02d244a0a9415484ff1172220c43990a90092221c73f806f023638a444290d50e3e126c84d8d23182236640458e2f219e1af4189915710ae209e1c585a5104d21761de88b71af116ae841897e8aaf16ac2b2855690ab4b3c6c148519f4a475c01e866b12651f7e0cd8fb6877b36146c7836580921b4c1b24383a21a334a1b2d25911710d8e85e8ecc84ff03345464257850209fc12b87190df9082e1b183650fbd081e38c83bd0705080e40993548403080410582070406265a427c7151e7d21369779233224a16fc33e8e591b89212e062943e907f19344b7483586e64d549fc41178f321e7c4be41118ba6174421d4003822e000c088450b809e142c7f480032099209687786348817103c205892c853f15942ec429985320a7c01247bd8f7a383a1a7c34f12d91e2e54884b70f15207e27b851d06bd0f262d483c8902b13cc28a863709de3c7476184748fcf13248e147d989e6182428a835e8757100c1d547c98a4e02ae0e780aa8f83013c917471b87263c9a37fcc85196632448988c7c87571c141d587e70eb50ed6945864c84e71bfc1da82730e350ac63e682b08f47031c8c1892b1ee510fe39187250fa90d8639d843f07e20d823aec291290514ae019852a88db13b488b41cb8396482a0b0c23702c1093e0d9824e845718e440f41cb8456072a1fdc40707f508263d1846c830f061c104473f8a2a47b2389c66b23c91c0e28b90da8c1313cc7b1445388a61f222fec0df160916fe26989528aa315442fe45bb88a64dba054c02901510ede01483b68b074e743ec406b800201aa299c0df293d14ae17a883489b33d0478a4489a3ce470a23ac4e70f8111be9da8f7488db1b345cc43ad80564c421c4cf410911055e1d68156869707546a042b186961252156c2b107120ab2221c45f1c1d0eae1d5852a88830704825443da8c61fda215c0291d1d107638c8384883348c44438e7f2471105e3158974882b004c1354405835e49521f7c3931cf10f6602d93d287a742e42cc43c9807213942d88e9d187e129a1bfcccd030e340a1bac5831bd21cfc50a8a1b130d0d9e55a8ab30b162ae21afc5a90ace15942f843318dd64ff2193c5a5030e03e2184c5610286188c2cc42b3a4e22322110c48f01d907ce110819103e50a269ae817484f70c64444427990963a8213bca6127aa) (ReplayFast.packedGroup 6 0x181a363c0cd1a511a9e15285f3011e12bc14a81a31ca603744898a6f09fe4b241be45f3811e12bc14a82a5034617cc303c0dd1ca517ce2f982b310fe375a2f9c2a512260acc65145638056519a152c607095e15741528e550b390a962b182a51aa5036604784af01b1158e2f981ff0ac5181e428859c8be71674257811b036213ec76684af02361acc2ce84af02363f2c72a82a51a5a12bc08d859d1caa3e54152804f01f606146518da700560dcc35345638b3a12bc047885100210a962ce8851095e0a942aec08f01b10a962ce82a51f96345c7ca927319090a962ce81b109f63b340d88fcb007a13ec07d86a9018e06142b182a524e615722b1c18501f63f2c7ca8c9f18fa00cc1b98563196a30242ac93df0229167604784af052a181c2f9859d01ae27f417f8dbc8b3b181c12e80d7143e06bc27c859d018d1a9e7c481432455181e7e385f31ad200f427c85f301f632cc6eb86a9018e49cc0c282a51a7215b46de42a5854e378417782a48be7023c25782951f8e181c04784af052a1b1c2f9822921461a9c06346c78be60bfc4fe8e9b01ae03140bc82b30d8d1b8e0cf92d68d8f4b5c63b4229835e08a235dc62b02351376019819f05de0dcc20a82ef06e61372303c08f095e0a5430386bb01ae13e4a1f80c70be616746a146bb8be6320443f91511a251ace06386a9835e51c2353c19f25ae3202303c08f095e0a5415985f30c0e035c27c943f059e34442ce8d148c0f345c0628e5302f24b5c64245f389fe16e2167c0552882035c01e84f91f3e135433391d11e1a01fc2b482cf029a31043788f5e8b871c5c8c245b98c46474c19342a586e60a943f6459d9f3e13541b9866710d515b60628f488ac7013c42b455f89fe403a2aececd1a51139e17780c68717185c700437d9a5a31f46f08d28869b33cc1598cc086931474a0943418cd6135490782c7006e01541a04295852a00441a4811b1a12330483e88b719e50d2628f90a3116e23421a0c0831d5e4a7c78f429580220a546848341007e046c315825d0a3e19ac6398c6b09aa01541638cf3241e020c9468559026e22144468193112e20444189161043e170c2e480030b460eaa1a0c11b00220a54a278d08852b046c1a084f90c6213fc335829521463c842ac8cb321ea221444b80af190a3b1c1a680c686833bc408d43118caa11b20e4c77b0be5004606c8011023600541a4804f0c622a5c5e78bc9179a339c6859195068213dc6798c73007213547cf84a70cc6199c2ac856502823e6c39c81c91a1e18e436c8765282a1e0c4af8b67068a07365b686b915dd072631884ff0c6a220c4438e2910e622048678e2f039246a48aa859d039a0c442b686710e5a1b8a1a4c0d90022046c28f8ce7069218c46608d0b18d613dc2b790d719e631cc369803909aa3b8c25388870ab205048fd434999ce330400a851f179e31ac27b8cf30da63b8c4438e7f1bc231cc40f803906271354253426187ca4d4a0a4c03d09f6030c18991ea81b3004427d811b04c203640a4908f068200f40a082fb21be0ad40638c85145203ec402881116bd052606c83410692328c01e84d510ba474401981410ab21acc6a981ab24f6031c1c2819127c1036602784fb0c6246546d38149193e135406c837d23a10526015814886e349ec06343498da6157c4644341805a052682490f30291098627d811b04c20d041a48c7d1f3e1354318866123a215640a083711a5a03641becf0f1f250dc601986d30a522214408883304c641540638d871a2d0d2628f8c6b06920c04063803d069a030c189434d8c62328c36984650a523c2c89d434989f647ac33681531946050442e803d21be031c1c2837305de26da1a0d4210235098608d851f1a5231ac3188da70da614a41308887193e39fc7b442a39112376c23480c684e316a428e84ee82434f2c1a440f99faa1b4c925405385f20f6c90f4011802203e408d8ce71a125084639805319e60b3426a862b009e126c28f87c91a164bcc898878f1116220c66881c1112638a443994631c5e46a48aa830d0ad619bc36081211a1e195479987b916ce3a5c063834d2419048636c8b670d421f0c5b94053823641f4684401181f2046c0088cc080a30eec1be40119a12339ca108c73019a33cc26a803900aa18ac5e68bc9002a1b4c94688851116223444b8811112620c4029834107d20f6c30384e309ca139c35d80330b72064c17687211a163fe496e85590aba158c255866100221aa4353885911a61d6c23591610efa16543dd4011832618ac9468885112e3fe42b1888d10620484443805125ba00cc44588b110661b4c27f849b22ae0044138826f10f20dc4151832b08d60e2c36388d30efe1d6a390c1ed02ee03dc66b45b987b6483417480b30b71181e1ed84d500722f3c7cf84a70cce16dc2ac81931ff2342c0f6851d0be2153c0bb43418c564a34446883111163a9c36987a3018e06642328341043e0a8420cc1371d69014e6848ce7284231cc0668cf3179a2f24668862b251a2234418888310e6222c75388850da613fc02941c58e6a216a07cc1c501f2046c20c872120fa046c898860710c2354a390c4190236071431580f909aa47442ac907d1b4e03641668e53010a21840bc81a9026e031c979871f910a223444b8811106217240018403043d181e6c386068833071407c826109f2)) (q (ReplayFast.packedGroup 6 0x15841e842658d8e327a124cea10235022e07d81850229004607b93868013004400480491f121fac73f94631aed004612484af0116004415980d92766330212fc6cf1a1d0926045800901b24b3c68541e78c9625ba004c08b01b231cc159808b095e0044124800901c60b34192806701b213fc26a85f7010e38dca458059179e342471385b903ce0964668400981b2342c0048d0884930acc257808b0022038c166832500ce0364124863b09aa17dc043895f00b22f3c3178e271f2e343c18b93ba8493038c06c84af09aa00e427b8d0b010e129c2b78e5f12b9058e15b88cb2912129c33386630aca1bf41f186ad062e0baa045d1b30116058c1248029009e3e240a187eb28c640ca124c7c3296212bc08d82b31b8218eca30802f0122327c0cd8325059a1354071891712be0ab4317883d268221b41c3895083430b3401c84d501c611da0b1c2b3095e046c04581630492097c01492d121f60bb47db87bb1b7a06841ab425f8f76033406893b119390926257811b02c6157ca5780410bee002464d4163895e13dc0b1824904be00a487d8fb702f234a40688dc10b5218ec75281ef1cda176212fc4ff174631ec64e80d10c7644041c480411c5631fa124c4ff019a0b3426a80e30bee349ca4580411c564e1c688416382c652bc63d882704f631fa0b1c5f70082157a045c2650bc646cc15984af023609240b1825f01164bca12fc2ed05ea097c01880c729624bcc65a888527323db43e4425f859a038c06384830b9e0d42124c4af02360acc13f82f50fc632cc17a8031018e52c487d84831c0202449cc81791ad2097c02784ff28c61b3c3f588831c0a01bc2908641026e16342ad824884bf013c018808909fe126c291825f24491f8e1928067059a00e426a80e318ba11dc0634721a6464422045c04f0062022427f849b110621cc105941b0115178e13282b30e42178c3f192d105da0bd41abc4af221e046c06880c709060c649d1835705421b3491147e3895e30e4a57811b27663802390c5e3221a1c823e4d16d19091c860668cb28bc7443469c45ab8a3a0ae416585aa84cb0994257872084cb178c159827f05da0bd406384f704ca2164241803121f60244a5882f5018e1f8c3e48c608fc700c487d88610121097e441888704be38a49e887e290c30bd406382ed09b228e242cc483009e13fc5d784d91c563212132c0e3059a00e426a8917010a129c1329123128d215e2d7824e906b0dcc0cd800284ff00c413f477f87c63be22f1c2b30bc61dfc41a86cd01a24b4417682f52292031a41ac0d1006213fc873922505ea0a849fd80c68eff1dfc06880cd09fe2ebc3678cb70c8e0e246428827196a079490b80411c55209e27f849b0c2e0ee499785208eff00c445c88851eda024413d814e8bc700c415985e325a243eca5782f5012234ec3e480c68bc731f42f186cd064a019c07182cd007213542fb93b505763e5c18b8fc08bc700c427f88b921ce221417682f51eda2f9c06380910906136494b42b38566178c06c8cf28e5b44dc7c745e38bc60acc396910d1b451cb62f182b3095e00c4396811b09fe446c6eb472d8566178c01880d909fe375c00486231bb23a2429087a3110a4e643bf45e38566369c2f182b3095e1cb408d8c3919451cb615985e300621cb406c8ca31bb24b4487d87a301221f269cc8a388e5b178c15994af1945178e15985e31b4e12bc39080310e5a0bd406381b3186a376461b863b14d11cb60498f6d1bb23b5443a8d2c8bc70acc257872109ee178c01c84af09aa129ca58856f255a34b4065895c85670acc39682f1113d02f602a80cb0179058e01881628e5b0acc27f84af0da63e3c44188871c5239fc46487c3230e327c69487c90e591f0e8868dbc8f734e640a747178c56065c99942b3904e1f0c36984af0022036438b82b319821f24639471781b201246f087b91d021fac2b5887319823a9438b48278f8612bc00880d91a12036427f86230a42220c4438e291cfe378446480091a16330476a8c7280130ee400440bd817a0aea004c4ff0c461484441849b0012157a40bc7190ad11f2601c805509aa032c46589a112c11f0e06c8ce68f77443469247b989fe37847f890a88f1f0a8419b923f01051dfe9c18d528e5b456408d4721a366046a38bce091a151bc6a0581768b9f0c342e78e2e8d4f0bc401886d50c52060a2aec30b12510df627285b11f363e7a152d13725e5041644288871eda39fc76583331d71036608280d9007a13ec84e82a481b30364428810481b3041406c837d0d4e34b225ac00b16bd0df608282a5035613ec766810506fa03667e580d886fb041415281ab09f60df476684af020a3e542ae437d820a0a940d584fb1d9a1a9c08282a5035616bc729851f01e6514427d84ff095e31f45f38d2906fa1bc402487eb10ba03e469d88730c1a18bc9c38e8b03be12d469e8023020204b40b986050cde3c6c3b28f9b0cbe3982378d2cf18f91a9e08282a5035613ec76681050d4e3e5406c46a7820a0a940d584fb1d9a1a9a354c7650bb91a9e08282a50356029428f8e5301e6013c1598da7194600b47c492cf02861fb46ec86a910224e1c60480c701ee15641b981128be7328c9678dd88b3b3f3c6f04105811e12bc14a859d0346425c2f94017820a005a2f9c5f3054a023c257829514de1a9c69c46078346) (q (ReplayFast.packedGroup 6 0x38b46f38dab08ca2bc41348b3e90db34ec1878d9b24f6379c424cf5110922312435c01316bd171641e8dfc882f37f4414885f107a13e43898d9b1c02370469d862b0da60c3c9468417111635b47538f510b89217e4148dfd10be005442e883d268a146c263849d23a244bc430c5651e35217e6fe8829002a00246fa851b098e474470a8061097e19cc8e1885982b6103241ec0091be920a66ec8dfd1b36342c41e8d3b01e220a470080091bea13dc9c78dc1207200c43fd8e7f109e32d4021925e909f3e7c14d92bc905314143698828907b366c0048df51a16005428186d3105238049c788271b8203d465a82a7115920a60048df50c56065c55293331b8200a4a558cb4904f13dc26a8039094e15947cf86670b5a4d1428d88179e3644ba40ac64d20011bbe3268d5d0ddd12d625a826c824747ac061812289730124987441184aa12e2122c205048a10421a1c34311b91d268ed87870e9213ba401c88b110622c443e86c88d8739c4946461d892a0a8c5a244c38a3601843be85010c3a220c29586c310fa0c343378f6122ce130a377c0f112dd062e0c593328a57146c03086cf0c3a14343be888b11061b0c458887d0cde1bbc26184df0a551e862b78b868f3718bc1a6c031069902b628881d522962034056421184221e6a1f6c7a107da200c3da87a5172d200e1f687a116aa1e745a847e3834a05ca3f0d3451efd09fe313827e86fb16cc1be47ab8b522052139c7ab04e51f260be92fe8ab70b1c2ad440d8e52213a0abc40d02ad10962d890728563109415840ff8b6203fa1bac43b06e91b2628686c88f8710fca0a435f89ee0d7a24ec4c714a504661d981188537127414d476389d648b22bad3050ec508de11d8237010903fe07f85748f77379c6f182bd1bbd0ab640b82ac8f67046c6c642959b8e33ac14a8dc880f701ec3d98cf9246d192e32589648f672db45b5879316d11e7e11c82450bb91e6e55f89c088c74d0c30f8462882325dc4bd879312f10fe61fc8de288171e6c205894b082224723cdc90512061034485478f9e86378a1ffc71b25110fae1ff83ea8aa7154c012411792b2045c4ab89548d8f2bec57c8afc8d372a2c5048a8888bf117c3c5467794764d7c5228a408c97258c3c989668be728f467c8b8f0f322d1a2f1c729267d0ffe1ff83f323590ffe4a183ff12990fc61f891cb166d0fc61f8840307ee2cb21f8cb0707e22c3a2e7ca59129e0fc4201894287f740440b843ed8f422e345c4879f168908261f68a4d07f62c4c1f98b30840b1e6c10287b304121e9c5ac44078b9e101c59483ff1691101e2068407161d173e54f8acb08062aa21f6c46107da29321ddc439086e0eec73245c1a58214a2147c28f25c116e6079864d1aba257a2cec9fd1d36068c07943eb923a247c1f589208abf0184894901501e9155680d8f6e8a5715ac2f644ff8a0a454c8798fe489630bc4a02443d922a02ea20ac897015d0f8e1b98561028240fa1bbc82b10522074714916286a315643308202869b0bc40c1420f841e39ba1a5c1410b310ce63c783388607073c734428186e6066c14042e185e64e6a160c2f5018d0af630885a11e0a484214acfeb1b950a3e442889706a1080e1b986b10a56080c3fd4281882a0452129ce27010d0946024859c841f073c1a5413382661602105c0fb051d03668608e188153065c1704089902220cc26e406f804a15540814017a59e33c2004c4af09fe01bc06c801701523edc01485c10a42083c08d860d1d96148c10582ed02f20544004825109ee19ac0cd814f018e4ca42d78f4b03b24e9c1608c37050d005e0a8806f001200fc06c84af0cd6411c00b811b0d9a094404482c10d360d340bc819b029e031c99485af06060af40ec825307510226004803f0cd609448da808902a20a546968c37103e17ca128c009011216e445b8dd68113002433586d3002f036403780290092002401f808909fe126c91188bb0a46439c1508885110e0bb41408e7f04a2005a1a6c55f00dd09261bb8f5f1cb901be2578009052a0f8c124806f009e036427f88751eda0b0433594b122b238ac73d8cb502363214176901d270d0926037829501b20d3445c843d04910f8e037804f052a217c651434d910a3db414a80d9049344cc659406f869a01bc7b68885052a46dc651406f852a036403793db20f501be037829501b200241f1937f18f901be06c84af0491005e00b806e84170ccc1948f87100638ba054c0d900520124044800904ba13fc24d87f70ff63db47148873041639fc4428e2f09623ae4291832d0151170606c8ecb00520124044800904ba13fc24d8883110e38a4439820b1cfe12c489f45b981b244dc438455fa05a03622adc4d50cd63cd21f1d07b01b10a6614c86768567397470b4295801222dc14a80d9001212bc2ad818f02360acc23b804f10be0f8a2adc0090cd60b1c01b80d90ab644346eb455b81b2002427f86d3206e1f8223bc19d1a710f8e0ce8dd687a307041c4c19b029e0e1e75b80c686cb16946a942b7831e053c901811a81b30d3406c42959086002206cc0d9052a1b4c6794295852a0adc00480d91dc6221c73f88431ed231ca14ac4af056e07fc14a43578b1e258a1a8c6110b810ade15b834d916e002215bc4af02360adc06c834c856f03640048cf306ca31cc159c4d527150ab600d91ae84ff) (ReplayFast.packedGroup 6 0x3bc30b8aa512de191c6e14267a71e131c28091c313024db430b8aa50a4a35246268884808b04140028501008a1324a5582670892112c66f8d0f1a12339c2d086d3251a1bbc44588830fce230c753887d0ad608742f685ef061a02cc3bd8cd11ea2031c1ed864d0d0626043e98071084e05ba225c105000a099c02286d3089252ac2648501154a21b46bc44498c22187c6cc4267808a52ac2648005020a0a4c1338d0919821844369928d061e220c23c8e2919a247540e0828505a70c2c3d18ab6850b0f6c0d287e302de13a44c083d884cf52ac3698501050a099c6de42858a0218445528430808b011400282850da620fa022c0050da6131c0028285020a140429288851116220c7b68ea710fa011406384490b8a031c263850124ea0874639830d11761e8c5648ce6808b00140828285098e171428080451a1222ec5528dbc808b131c8e1856b07d2140429288871cfe220c43e888b1d4e07fc2d0821d264217b4186871d08960b4c5e48c731176339c01682a700ea011419f42d3954a131c8e1806105a610c2224cd0919660bcc7654431a42a36f2169c03f0aa50a16002861702090a0637293e680df018428d803d09f2031453789fd2252237416b81e105a601bc277426f88620a6c72c930d09c612f2133c6171549098e52e8373105108768e193771ec107268458f5a80e31f7423887da800b0414628891b1bfe001427c80711b2a09bc1318def0a0e186c2b7826709aa05247cf885d0cc6474469b8f7d0ab215940e790cf1f36201c4048765110220bc45181c90439099e6f7856f1b2a37ec09187c11a6d098e1318db91b2a00f427c930d09924af499a86610ab234dc28781cf0d061b844028809102220cc41788a3118e365430d8dfb0c9a3c1c13380c723020c04871821684df0414002807104c636e46ca803d09f232c415390d70c3637bc13784c710ba47442ac8565103621d46b380f3218d09be6588d95028e193445c856301e5098e8518cb121b24b3c6f74071800a0414038891301ae3e546b388d71bf637bc16794771a6d01c60028dff020a32c40388db9054e098c6f7826da58e21ec3fa8f6a84c713e448d8c5104c606c432384c7093a385442f91d084c732c46dc802d054e158c2248d3680e304140028cb105fe27f474d80c502f2068c69b82851acd00166ff81051a0e01c46dc82f1006200146ca826d1bde141c137803909aa0a0427b88cb094e19842ac861b0ade063c0a088a9012e359c3ff87fb0ffa20e4409882f04c6043c92180c701ee07049e34281820a01c46838db905e250146fd426f84da37bc6ca88a7196109b648d828109ee09b441380f1109d09b66838d951b7200c41788cb1054e131c0c7813f012e1ffc3fd88391cfe204c136800d001609bc490810e8503341c6ca8db900620bc46fd85a1032e185405491091fee15643fb875310fa0a0402d84c9257a1a3c27184bd0ad6143432693650bd90a066ca8d07006244243fe882f0fee38a40cb8cb101ea4b7c69b866911b9001668380711b720bc46ff891b18a204142588dfb09ee00146f78281196200e42b784d51f3e129c38a86631efa093c6f1830b06e622b2140c1051bfe01c42588dfb000a37bc6838db9054e4b1c7f88f86800b13dc6838db900620bc400280390b5a016c2648293257a093c69b80831bc60c2c0cd809723ba1fdc0d391d91acd00163238d071b7200c41788cb1054e131c27f8de303360dcc04b87ff0ff620e440980050502248633094188963341c2588db8923f231401790051055247627192bc80e304140388dfb271e37bc42192cf1961052e80b91a680e304147258d06808b01c40a580448aa70954901855292330dcc6da49158b962792485cfff086907760ee83d70fc5235e27c884e8bcf4f2c2f34431a57a138c01c84c922ea12aa1fcc43107f11aa6323849d0d523e6a43ad3450a363d1c24e887491a717d4843914491a306448e348c784c649ec6f1483f81ea20fa45dc4c7238610447ef40a98b4202a245cc8fb12323b6492648ad8ace4ab41c28a9c914f435c8178ce2913f4c540014889861e438210ec61b248605040bc821d0b361774230872b0faa194a43cc1912485048e26a84f90072048a43acf1b09dd080e0cd8202901b2034990468389aa1a0c6e2868f1cb20f649d784e30cf63e7a347c039257a12ac271867b1d651a0e02d84d50d1e1a0c51a8f9e90e350146994083a246081c041486d8c9a0d4630d8b6684d3396490741059bb2041427b82691bfa0024703891b18c237d432384ff093a131c9c78351036244b470a885f8bba15943b28f9a86a337040198de705de131c685830b0336248c42f80ef1f3e0d4495e485f9bce37041b982ef019632d415386d314ba20a690d8aa089ff13dc8b5824f090e4e7424e410584d237f40828e0109f220a469d80091bea1c4c6e0885909fe32d242cc4f901ae213a414ce0114de0b3c6b681871969158e01e84c71e8e38548e891c3082f198c42c41059bfa158c7008cb51a1600246fa84c7082e34ec077804325e604144b04417898e470c7ef86d30a06104420b45c581de2582208c03f0821158e6fe8d0b1c0200246fa86d30a0652ac20bcdc10c462a92134cdd9105237f442f84170b8a34ec2828269196a010c6cd8563196909a669d830f0da6133c01a8d9b0c6221b46e091d7058e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13544b045539a0e032c81c90071a6d01363c880c70eae0132287c76924de103439393ae8983130401b450789aa0b1a260c4d509031e44163c2c70cd64204351901f09b6418a23ec5190be107f60d9803909ee129c2b288cb0cc629a47cd926f0482090c0fe82ba888b06cc2b287150e46407c88f8663071a120437e83dd08690136185804c873b1e4437380c700123c244bc432f861e200a170c62f059f140c552404d8dce2b32025d3cf1a0d00de025803710b201340048df6809b0414026803682cf16c42bf41458ab2130201bc04b020a00dc6ed8c35186e00246e6805b0a32132475983c9097a4a142bc81d2806f012c0828ed51236002401b8cff1982343c369851909923acc1e4928502cd00de16781450da6016c28c85e30e5a00dc70241458a32132402d8eb30792178c76a9285250e1b4c0a2872d006e34e20a2c6d302890b3e0048df704571b4c01780091daa34c43968df309ee08ac17080c683a719d47bd8e271b89059e9438145861e2bc2025cdff00960414026c0d7287e13e43208f95006a13547cf91d10e2a0a040ad85691cae1bec15d839f073a11f42c1404b9ba6341c6ff81050002378c3dc8de31daa34dc02585071bf5012e0178de3189e312c89985610fee1fec3fe8e291c4a204c44d93991c9247546b3800b009a012c0e981670b4a043c2e38145088900060cd832f1bde1464628891b000237ec01bc4f706be4af2000c2f31daa34dc04a87f70ff638a44098e490002002c2b08115021e0dcc09b8db9006e0b3a197cc511daa34dc48d8641119220147b6832f1bc6143c0bc819d14d237ea287c039012a0bc445f8db8865f3b5469b88c9065e2012283c4f7045513fe7dd87f71c5234dc4648dee89c300c495444c18cc2080a238c0fb030a4bb2097cd2b03aa353a082c105000a376c6e983e108e2361409788211aa504be00281051bb6019c6e983e108e23614260812f007a00246e690c701e642846e980091b9a00f427d85650ace21d2267c56f115104be01e84fb186e00246e6933500b6235c26492bd0b5a4c342b285670cb6208437e8d530eca52ac09744c19ba611c46c285011bae130465180091b9a454c4418e2925be158c69644c188e236146eb84f91ba613046e69335257a34b42ac8193216513060048dd288e3374c03384711f2a328c7e58d2d008613046a9925b234913060048dcd09f6191c61b9111265615942b3876514a911c66e98dd708e2328c0048dcd00de12c643f8d2c88e3374c6eb8a1f122621640bc8d531b9a4514046889507724b321f0c105000a374c2808cf307c245646c243e1800a376c08284710896374c30b8cf30a020f8442080c688e300146e981051bae18442d0916919e5112e6e982ab80123732097c2ab025d0f8632384fe84df3fbc02d84c904dd0a560048dc90ac20a521dec4e309d2093a11fc7270981075e3d1855c825f133c02d80351f2a16bc0d582b51f5600940eb898102020f6403293af09d61c9c339823f26a60bac511812e847f0f941f08fff0dfa3dec399876b1b5608fc3ea43b18086149a167c2c71b5508a628384e0808b01642374005820a001448d8045045200e416784f707623e54004811b189237dc8518db109aa21747cf814923a2198c2b2814110423df47cd8d5f0eca06ac15a82ab018e0e1423283730322262c7d58a21078a216a155c1ab1f2a0aac1ef90cb01050ec62808617001233fc4218db10da62a921adccff189237dc6d88f7d08950cbe1798e94859f08a40228105000a14041de82cf023600246f984d523a21564091832f1a610b3e1de8105000a01141148a1f02f2244c0048df31abe03ec26a82cf23a234c42ac8fc88453011408280050a0208a41ad800919560ec46d882a70c2e11c408d8147220e01d2238cfcb1d0234c21d8c85106b700246fb800919fe13dc280861722b23a1c0a7811b033616bc12780c6845301140828005077a08a408d80091be62e546554229845214040048df3195636c43088521054e00f427c888501121aca114c66b230a1564114811b001237cc0c983b0845308a4063800906b637ca1fec0091be50ef60228105000a14040048df319fe18443699214808b04140028501008a13e401e847100b6132499a88d7257a035c85184b10c2e020c36983bc855706ac1ef9353220a10d409582aa877b2d9c2e985d11d360bb41de80c70a1e0ff423281cf11110ff66bc8373061e289c5958adb07fa0b54584450f9a4634a41b98191144d12c626484490c9a1b4c5b3432f83260cba238c045007a13e448d8005020a12c4263885d23a2159443a84710c2e03cc72985d30da625ba238c4c71c2a00f442e84f923a2159443a81b10a1e1b4c238450f975e1aa465b4471898e185c5b385290c8e220c7148470896301140028105098e12c42b185b889631b4c2638ed70ac612c46598d391d0236f2258c4c723a2156415e819f0d6511c67e18d3c84cf050c131c1411921011648d8005020a011427b8263099216b4421884f104e03c436982668897093c169c0310406031a133c2671a7a370c30b834d1a1d099e12782d284c70114002810504c603d4263826719be414463942678da64e3c280861702a62a9447e8d79028e327a131c0050da601149c7826718e6343c673864709fe0a9c063830b0f46098a133c045271e0014082850104ce) (ReplayFast.packedGroup 6 0x1af474d81790c46324463e8c85038616941bb8263042d11161bb821680cb0f4401e84f90b7a01947e381bb212501961e88067088a16f4303844b09f2181c28f80c7098e1c4c70a91d1193e199c3318373070a2ebc0a9826302b6262c477840d0132018e03280628897067c0c98c8a888b11147e385bd0dfd111663e8607098e47442ac80c7192232d40cf90b28457067c15e8cb482d7073c0b5822a87a34434639432798e6321489987fd11360c9a1acce4b19690b1628181cf0e422e7c003c007015648420b5c6bf22fd02360b5909b011904863a68120811b05ac04682c50c5602340b582c51f5a16f41ac8cc5278a0704928888d106238c21acc08d02d650f41ac42c59f5a0b121dcc14719bd0d6628f808d02d63eb42de864d1aba140c1ac81530286238c47093c5038202cc4e48fd91eda0ee435f9156877344cc5ca8cdc86b3147c046816b1f5a16f43268d5d02a6050c47d431199a2337c6c58d0a8453199c7cd85b71e360f94144416b82d600f427c90bd2125018e28c84bd09764ba401080630cf619f492083a9079e122c188416ba21a21fc660408d80ce0f448868445213605ac28f8c6b09362f3c31183192662342c2d083991fe64dac1dc82291a1e0704366808d091e4cdc05c8cd106b2007c010805d059609641d44445a21a426c67f43f181ba50fa1e8c00910fe34c21cec82b105a207473f936702c90d6e5ca811a869b034418c82f91dd90cf6280861126410b1ea378dc0858b443466f4295815e421c82a422b8b4220620a6c2c50df904863a784ee817b2a5450e8099126901f602a81210bce01f201bc2f31a0d000601b8001009a026c27b84d51196199c3318687017a1b7a06bcaa51b6102f6243876d049e191c3eb87251ef9013600080bd009a053406b82e0817b013400080d71a0d013605e804d029a0aaa05ecdd3009b013405e814d006e08ac36f41838c464a32026c04d029a37ba026c001007222fc05e8ed5009a34da05ec001007222fc0c1800101ae02f40a682e08307053400080d7006e1b3475e80bd052a002416386170e5a37c205ec00101ae341c01b80bd0306374a05ec4d50072026c06580550179060e00080d7030605346f7804d10e234d2170c00919fd062e311818a858f002455292151b5d074e27b885681af035ca1f4001807200dc00080cb00aa074c27b84d5254d074e0008055019600e401b809b09aa02f6040868b1f3e12ac2718281017900060a6844b000205362648039006e026c36f81391b8a053416387270cf2074c98684ab09c613941ec92851cb10b1e264805b1d664ebc266891c846b146485641398d021a2c75984e32619000601b86df00020b3c3c884d50072026c00481391f2a13dc42188cb094e198433386630ab20d6a09cc0090d9a135401c809b0272035c50f90a31c2a474443781790d16199c34385590502056c042823705761ddc11a87d70f0a11642e787ba827300240eb800919fe37cc18786230d85000669b8de309aa0b1c7ca884311962d8c1858667070a37bc26a803909ee129c4218f95006e1b7c09c80011b7237f495683730ade2a72163cde3006e1b7c26a803901360b1c17080d7143e244c8518e1523a221bc34586670d0e0a040ad8085046e0aec3bb82350fae1e1422c83f1069a0cf46f5434d8c1e37f219ecd630f2a37e2170cd0712e613fc6fd42cf801234c209cc13919c50b1e0bc8a1f1e850a4e0178202850b1d5c6eb42458a96175a086c373033604320f3c1a707ca44e481341838306341a0ebcef3018d060e1788db8812b0bcc7268094809b23244028f6d005e40e4048819d1b69012e1799170806f00dc48d804b1ba630dc0268859052633cc696850503ae13dc427862f271e00bc3679333030605e40a787a314d24e64117828483af00dc0258dd31bae18a402682931a5a141442c8cf30d9e4852026c44b0097246c01b81d7009601349c784f7257a159426488cb0e2a16b436a829310b2079c5e78cc1061e11f426487911a161df449841e78daa079c1708d2883cf1b54282862f0a4a220c017830f1c524ccc1e8917e809b00dc02581d710b213243c882c70daa1324149862f009a34246738cc1061e4a3440188851116342c44b8ea7067a031c9cc832719a1013602682cf1a510136282834d0861012e025803703ae1324240404b806e075c36888591a0e3144264805b123600e43c88db9009613dc2d688cb257a213c333865b0aca020c28386fd24de06cc407879f088a3a2c7338244809700dc6fd86251b72075c42c8d07052640e43fb887d0ffe22c41788d37099200e4026830f25f61b241508dfd1b8a4e640258fa90466090451b41d783ce210c0f38f95006e075c36a839d098233fc6d8862f12de2a9431d8f02898300240eb439d8daa032c0048d3119fe1e6c6d841e7898200dc0eb86d503ce035ca1f839c83cf00dc0eb86d50f2215742a98ed50c5e079a2aec0cb0aa7002467f8d311b621a9c6f941d7806e1b440eb450785e2031c185838508ce066c1b991dd04722a620ebcdef0a0e210c6f7850703ae06cc27b8c51123600e426a8a69094e18ec9568b611bf9075e6f785071f2a341c6dc82f1006e031c18584671556075c06387911cea066c50c4507806e1e446fd850701ae287ca1f80c70dce1d5c2338b531cee18945c54507806e1e442838db90aa6)) (q (ReplayFast.packedGroup 6 0x4d32081c51b09ee157c8948f6101ea0784117822302061762231c4c70a3613dc25484a70cce11662b2848084c7018c231825b1a5a00246e68263007a4e3c2638dd91b4e00ac30b814324f62dec06384591b0a0dcc58c91c1139912062638a6d093a205a17fc4f91d9a0bfc721446380c634b4231825b00c600242408dcd0a3e03bc26380430a3e019c61b8dd9011a149c7118d851aa604ac36f89608903018c679446380c6118c12d447d83664c5a231c0091b9a098e03383e084b7018c0328dd682bf4b14358406380c60c1c12d806500c632cc9c78463007a057c22c8e5502a6131c8e88c9f04c6031c0c883730c6227442e9898a88c739546484377838628b212dc06304b6118c63e8c910c6250cc1bb44639f5a31f212dc06700c60194659825b18e60f8465a8c9104c60ec4181425b98e64e3c1f08c9f175e32d401881cd01221fdc7b689ef110a32140958cb70d9e45ea0e6c14f033607320b2c0fb03aa0594411914a8257069c05386670c8e04aa053c4c709ee24ec8ce825b0952159c00d907080c7029c84d806288b30e142b385c280c7029c032806307fa0024698803d09f2427472a811b0012429c6af4063814e019403142fb8386416c84f406380ce00f4031883b02a600f40af883b09f2131c76b885d018e050c70a91d1070a159426389cd05f60ec44f085d10ba6279c207899085f7131c28c85a914da13bc7cd87410e9a279c1fb89d280c713e428f84c71dae38548e88d3918ba36f433385590a06010c0168fc71b3218c40a38f4d16f6440c3f88e010386224428c8d6905f6166485689410ad6054c1c2806287a70dcc4db41cd818e069624181a4814f019405381cd07fa0b841e9904502350f4e9d9883d04f600242f08885189a357a110d2c70ade0f4a0e6c0a700ca019c11081cc820701842b281030afa009424f91c28443088422c445b835a031a22cc51b268a127489784c723863f7c7d68319278a1ab40989119098e050c0a9857d127619e4225c9e9138e1ae44f1443f930219742be42cf80ce08869a2835a839b019c68481cd1c023eb46cc82771c0a402c6b486d9098e3f7c33a851f06324f143f081eb0e6a122c40a41cd9a12131c8e192bf00520c649e281ed0bf217fc6cc8d3f0a0618c40e69332827b00fc0308319278a3eb412a91e91419029e03280a707fa0b3c17080290086050c7c493e90fda07047b683891f6d029e053806500ce04f41f08d38827b0194053806707c222dc110813d0052434c6cc413d8442019c02184c71b7a04f417a80c7273235cc6b4413d98b6315c28c8a6d03fe010c28280291d964e6c5258e891ede1fdc367858d027a165c7148e051f5e123c35c86b709322d0459c8b3d16861cd42bc867528751096761835e8443019c11043e18a32131c1dcca6d06b7131c27b851906be42b4253919d003610947cd42219982342428f822101da054c26383b911e908862d485190c7600ac0a1822127d21b3c1ad4221805618ec2d480430a32050c7c493e91cfe070444386030a5215cc317822086b707043018573044316a428c8ec309ee17c41af93631a1d029e05380091a6220f41708617028640f2053c06500ce029a0d2c2f909b104ae24e84f70bba17643b28a56814f04ac05381a5044108fe394823e834b1b3428183e106aa097c0d2862f0c2e381a0d2c35b090606cc0148e890a420bb444188871c5239fc7d793d903490f8636684f70a061db4242843f07c2127412783b106b50f8627b8cc11a164e3c24e8ce7049e00b40a18b7b19bd088636685030d9e381468480291c0234e41c585e11d120bb411043558d9e34f2053c12b08b213dc281845b018e1c4c1aa860d07621f7c3fb8e2922f2010c1f0844b014e123c88981a7265607042b387730e8a4d421f0c7df07621834014804307c2069c225d2c508950d560148e890a420bd444188871a52309461093a88443221c73f88831c5200a428f8faf1fc60c34150835304420d5222dc4f70d9a031c6608d0b0706097c263871319ce00b41b9814316f6337c247864716760e1458c4459818e342470088b71b7a500435843e18ff639fc3fb8e290086290c7d8435b8052050c8df91591a4504ae1ad812b07c10ec630b86311b3506960218a43207904ae17c81a507623adc3a1922908b604ac0fd43b19a7238041d88d98834b0be424181a5244e0c3422c84d9128a2f9a22cc2f9034a489c18689451a710f861f085031002112e0a78fb687c30e0c1f043f186e6243a1f0ccd11982342c8b791a487a31124700435b86b60e0c0148617286a34ea1c1c6171a150d6e063835b0a5222147b687de86b751b46604187a39a3302032c065030e328a0fcc6cd0d9e04120c3c06503f20f441c1800906b6061c6a6435b94de0d6a1c1c009221a33aa13bc6350d9e130a0fcc06507a216f42b1851f04ee131c07a838303f2122213bc5bd0ac60f84281915304ee22147b68fb719e50f8626391c303b61b8c06381a52732260493441f98b7a147c0fc43838a3e03d42de84630c9a054c47d8147070507e631581f887a301942584327a42a023628f86cd0d9e0f82032c08d00ca0c1a0b5ce2902d50c1e0048caa80cb0234032909b060d0b0e7b6881d05864422183c08d064e0234183806486ef31cc64882631cd10c1ea1e8cb528de31ca032c3d10a06147c03283f1060e) (ReplayFast.packedGroup 6 0x3ad409b9478845f0a3c11c822f04be3662117c28f045d097e11c8257008e3e841478503008e132402d8519097a15e475980cd002a08fc16686751b7a34e475a80310c6204dc0c79333104a02443668e050ffa11ec11d882f23c635a212bc0471f42342211cd10d008e3e841478cdf051e011c7d0818d0a06132402d8519097a15e475980cd002a08fc13986cd04ae19f475a8cc104be04dc33a847b047608e466842578d9a011c0c684c900b6146425e85790ad63acc00a823f241e156412f82cd0cea1a8c75a847b026e08ec12b8cd1082a223a139c0470992016c28c8eb3002a149414f867d1d6a04dc4468831110e220444288970992016c28c84bd0ae615ac11f8f9b0e72064c2b0821f0b92166c38f8272853f221c44080470992016c28c84bd0ad6483c2ac834a851f011c02d851f0bee0132134c26f008d096e02d84c91fad095e264872b0d1e15642cd423b8992016c75a823f06fa146425e85730af2055439a86a30cce3e6c78d83e50f061d443ed87670bf23bea11cc1c30b4a060422242238a3e03c4111422f85ee08ba11ac4a10e2a17c2117c047002a0afc33584c900b6146425e8573047e00e4907815b04ad04e602384c923a2385402d81390cf23ad472c93ae8457011c2648fdf0fce016c340867904d23ad20f8c1f106423d82111c0470072132410ec51900b6432425e418d8c4618c466d418b8992016c28c84bd0ae63acc11f84f91c2a474432b871523fd060e4fe90231ca505ce27b857d0aa20a7a0a8c2a724ad040e49d80758ace1202031c03d1e8e040a023c047060e054403a885100c6011c0a88075001236c415380090da63a048e281731a6105460c180630012011c67f81430052002436991b702a240cc44282231a61060e0318009008e33fc80c8db082a30634155407580c60024023818309f237cc1b18063008e00246d882a7030637cc93991b71a6222144438811106639fc03a818b018e212c0a8418b854e00f427c84dc830700246f9811919fd05ce7e5811a82a304fc08d414d8b6a13ba023c063064a147c0c58183029a0bfc0a88183008e053442e84c723a215945d78e150cc61bf424e818b18fa018c187803d043a32d430b825b193e0c9428f927b018e40c41b9884916fa324464281b11f220f9409581730dbe08bc593421d808e060c5d7815106b5060e0c180471966062c63e8063064a147c369830f043a32d423c8c850b3a0c0406384c723a21564115421d830613e428c8235008e060c6598063031631f40a884c71c2a4744331840d0c4612f4946804125d507460d380a6831705340c581510205062e2b1814d829a4e3c0c1c063008e1b4c639872d196505360238c9f008e31cc03190391eda22140a68cb504b645ea0a6c151008e31cc03190391eda22140a683e1196505360c1806282331b4c39640f9998a06e4472404781f2011c0318151098e3b5c08c83e12562096c6949179054e170208cc047007a13e426384a71c2a3b5c07c80630232199c2ac8063064a147c0a689fd1d3603cc0d782390476031c0ad90310eee101c311838a829b096c1768301018e05347e1925d1c520a9c4418dbd242237020a6c25b1a5234e48bc8d3b054e0a3a08cc663098e129c0a88519046a29b47cd840d0b6212ec277866f0cf219f435286d312e234a41538a7e81f3011c0a880f9020700f423140f98ac6011e031927303a2018c0238cc10a061b4c01480f91a76040c9c78d2922f22a92081cd390c2211dc99940f98052018c369850302a20f8469c87171a464e640c58d16808f131c0a881d100c60c9428f93451fbe470c0a686d3055a10446858ce7008e342424e84f708c6006c00e87430622040c1c1824f061a14a42958d0e808f018c1538d0b0da6140c5e68bc9238615ac7ef83250a3e1844908888b1106221c2618ea710fa39fc002833d043a1a0433c867f061a0cfc15380f900ea2a0453e8047076604643808cce855b018c0a881d1029a1b4c26391c30ad64d141ad8d09223a221c4408308829b131c7ef91c300c60534208825b0a064d140a894110a460bc46e082ad0986127427b8dc3049e45641ea42ad84b6140ca0882f1058e4e220a6c4c71fbe19cc33a91c3268a0544031835b0ae615e40a68029237644349c44287854e0bc42aa41d180c60744143850304b60c94155938f098e33043d1830b19ce3f7c55b82a70d02296a143c1d102a20f820e8c28700c6096c28182ab1a123304031825b0556342c3088523110621f4263821d061a22ec15583250f46074467342ab805225cc873428f9d920af4204828e850f140c0a8851900c60c9428f82ab04aa131c3358e99007e29b41d68cc11bca018419091c3004a15cc2bc828705590eb64b988de8557018c192851f0f460c2c263892301de379418688df19ce1b4c0e8426387820ea212dc3250a3e1b3436a800483c3007c02090611da5074615381d080cb002c1d6406380c60194651414d84aa24fc17e814d24d501960f0826300c60194155803d00ce118a032c1e104c6018c032825a856f204473f88ce84b700246e484f90a3e019c2638e1523a23f7c8e1806f0cc619e42068d8104b6375413bc2770209096e0048dc90a3642b2111c2b720e9078612d826300c60aac9a28067098e12741f08fdf011a118c281866f003a146c89786a51bb2147c08185e1061a))) (q (q (ReplayFast.packedGroup 6 0x83e0038d748407001c6da41f9800e338a0fac007183507c60038c1c83c3001c67641d7800e34ca0e2c0071a6d063631d85a9034e07640ef824682e3001c68341639f2a058c26b94910c8a4c74072837902e232f465f88ab198505c607284d70c8a151436d8379263a52447ca81711a0233f4675877d0c320c3c5778e6316d905c607284d70c8a151436d809b06f24c742df912500723d94956868b0d0e0204042805922463e540b881fd07422eec5e38323061e15bc576417186161e8c1b34163800e000407182cd1f2a2efc5e084f7007213540b140158aca00520b5c0df1f890556a26884c828b13cc289803d2566394a09dc2f10e86352209cc19910cd046e06382851bb504660a0886a81af23643c040ab828a129a004c1c104c1001e0048006808f40c41c285672355005633384d51f360554129400f89ee00e426a82cd25ea38dc2538085276a0164891846f03fa071426d4007800e011c421800f002a001c055851f008e000408d81190072048c6e68db11a620c3c318884906e102ae00780150a3e011c000811b0232140c6e68cff0c62035a00ac047000e13dc95e930d0536132402d823f0a3e000400a8039104e03c41ad927b02760ec409c81050f22473c24a87e4801f003c023836b000e13dc01c884309aa3e7c25386610ab202ac08d8f95010e448c6248cff1b6207f41694155862e1dfa055c0470072001c27b84d5094e15647cf86611086003c06690911a6233fc6d886310062050473480ab040607041c38d5e801f011c00384f7257a4c347d0829b01c6055402384f7261a198495e85650ab2132402d823f06d6033401c88430cc63e6c0418d231af2337c0188203018e0d6c0078d9b041e35020aac047000e13dc95e930d0536038c33085590992016c11f836b019a210c1668dc5026e05ac367815506b60ec40b880c7052634a41818dc082e3011c00384f7257a4c3414d80e306d6132402d823f06b60ec436682cd1b8a04dc01c8843010615947cd8663019a003c0b88e0703ea0d520b8c4f7261a4af42b284c900b608fc7cd87650072210c04186630ace12143e18683190e1ec42e9890a82d748f40aac047000e3e8402382cd1b8a04dc27b92bd0072132402d884301064c342b2823f06d63e6c3318559019a33046738033015633441ad8d0b039e003c063819110f20dcc44f400f8a1e0be400740aba0aa4c541bb400f835a0f7c21c40078012003c6f98009001e011c00380cd023202ac281851f0002046c0aa8cff1d0a075c6e64155800e011c066851f0002048a055c0090a06003c28f8047000e033400086bb0156485408cc6d31b9902ae0078007008e33fc046c0c32845001e00783fd0012003c003811b008e147c02680e31a620a947e28cfe800f0024003862b001e3734698928d110a220c4088e29294d001e007808d023200246fa8d3119fe05ac0cb87f71106001c048408d808e424405586cf0d9a140c0ff80150c56003c023800919fe34c46fb819709aa0b3445b8db1006244243fb87fb0ffa38a47128813105e0b246af808d02aa07048258217008210620aacc4906fa13540638cff006206fc0f0817106e63cf475a408d808e0b3417c808d278502ae0558119a122011a055c00f116e0024281862b0156485467040ab8a060b840188716811b0c34a529196801f0234147800f0156147c7008d99023208ac13b4119851e02ac007808d04d2375c6cc8e010a3e34e407886e1027238a408288830c6902360aa8119011e0a3c00780ab1b36140c0468449242905563158119011e003c0558503064d046608c828f001e02ac02384c90a3e366c66f8d8508924cd409c86d3251a00141978d22823302ac00780470a3e046499a822b04ee342a08cc0ab001e046409dc51f03f10466055828f0a0618ac00780470992147c134852501e222148e88139112e156408280af0f22194430e8193057a28dc0d48d6c8157003c1478015008e062c0558d091b32375c28186310da6484a055c28f001e04ec05581191b0902ae09d8047051e003c00a818b044607c402384c900b6146425e85791d66005411f86751ef60ea475a83c5077e02ac33591888157140c3158047002a02ac36686d30d9e376c2b0915d04760d9209dc047051e00540c58cdf051e011c00a818b031a132402d8519097a15ac0078cf3251a2214443888d112e204444088310326050446285610006172498991610276166a007c28f001e36640aa800f045e0a3c02380cd1a7238040e783d10992016c1668eb5026e39a20aac257001f0554007822f051e08e67258d9a82ab003c0cb862b008e03341178503051e016c26480690a3e52ac1668eb5026e055469d82650062442438b873d0ffa1b341aa8753105e226c10f8ff908c21564347864d0fb907d63e48d7082ab0a3c02380cd045e140c00794ab01561b3c36684c900b60b3475a862b1f42147c32686830d4219d412d815509c64af42ac8239216207d40dc93dd1ad9096e12d86671c1a15a448e83d88473005402384c900b60b3475a825b047e16dca5586830d4219d409b862b0202055427192bd0ab242c46e083e31cd241946f34155832e0054023805b047e12f416285771c0e11eca168154815718ac38b80310861003e0238fa1051e337c11780471f42011c06684c900b6342c660816b11064844055800f059a) (ReplayFast.packedGroup 6 0xf442e927b070a091c06340dd807a05140b184d123a215940a082b5035651440ff815324f61eac0bf80dd2562325a06ec30f08ca0bb40d581ff032203744c782d51eaa4d420bfc0c7192a36940c89098828b07fc0a9814502c613448e8885d007a49ec063803d24f60e140bf81d505de08da0eac1d51aa508de123809903ad07562ac8fcd194505fe11b814102fe35220a2c4d123a200f437c814506f20752128c03d03fe094407990c70361094601e84fb213a06c2123c14111a103760d581ff028206444c480bd24ee4a22004c4fb03fe13547cf91d100120ebc06d91e11c3e329c06e815d036a4ab42a286d70d0e0a8c10ad283024d002626a91d10aca13ec7cf866310ba5174181803524f60d9c232836b12361bf40a0819102fe0854004829282ff11940e1817f042b08548ea42379a86429c64a420583860a120f3d0592485075e0a083d283630cf48538292802f005c68441858a2612fc8b9801923e905ae36d80e709ae49fa00bc1711eca005a02bcd0120f2343200bc171006e015c0ff816b01d6005c65c8c67030a01d465e4185a1ae3d3c65f4017802e01d627992d50136144c03a401798e63d3c00b416b998204c4639814719ce00b45bd8d0a82a31b7498541318db6044e26880a080af05c401b80571982047c67985bf224a199c2b28663022613cc5e78bcb215d044e1878515255a044c3688d0f19fe342c321856f0282073c30d89f115ea29444fa89688227145467f8d0b0ade186c089896b0a5a25a2089c5310a5e2dfa045d48929160ba43a1830a80ef044c2df405782e2039c279803703fe135c09786db059a02149f1804788de0f34385403b87b606b475b94270e8610e421b8451062a03f49be403780223664008803b008e04c469c80df1ca2037c268803d0df250fc2fe81892062054427a80df09a200f437c8f710cce15a42a5807b0ab2394c0bc81890bfa50fc01b8e0100ee015a03dc51325aa19e425d40779d02372487580c680af00cc6528c8306e603ec0454037807a13447b886f90cce15a42a586fb01be50fc729815b08e60a040c485fd292214cc15d8787071e447c02b80331c0200dc03b868b13ca08f41028e04806f156411b8085026e384c03d8d6b006e37a20a8cda31b7636a42388d468263004401d816b008d013636d80df23c2135c16682370a89011e14d81d71f8e0bdc02692b104a500ee68480118022337c02383070076132c2898bd710ba11648e8403b860e144426585131e260ebc7b2885d23a21594098830f192200ec6cf8d7900861b440a8413180ce1202092c2a7041d011e66f8307030a049468f804701b631e40d88307008e036c2688130808f0c1c68f84d106f234842b7804718f2054c0a189df255a4742023c30709a247840da8d1d1a3e0de4690856f1eca47440238d1b255a2c5a0d8d2cf1a4104960f383070362036c09280db0263054c050809b0a2a13ec2d484ef0c6e3b0c8e88e150aca1a1c7cd89e50e8e39b40989262824b08a49588c8d024a323a114cd7d10aa32220f3c4d1060d06c618381b102a613441bc91d11c2a07560ae92ad0a8a1a1c4f241b1860e13441bc8f3b1a8247840da80351eca474470a815d0ab217542a286d70d0e4fac3458495010a04dc42d838f0f1a01ec6bd8de91b3a00cc01b418599be0c1c0b1c6db01c213442a2815da3a2174c72940dd81c21b6c01a82cd01ba38d2097c0e70db64cb208fc4d109e6449442692330c6e19e408541138a2a0d7a084c4d1059a039c36d92f501bb021402c8057279a11ba03acfa70aca01d2053c619158500460b1811f1dfa071419e81b11f22037400892b10086144403382c5054a050c0158f89259e440c3f5825b038204bc7148f8d1c7a04041868229014d00469588c090ab2010c0d8802b02863e243f688111d360bfc180822b06ce0dcc0848113002209da08fc17102c6047c66080e90c8a31cc0c284f3002e144c2658f13256233c40ae8dda802f4ac400b8cea830b03a432284f3030a132c085809b0a2a16a4761835a830b4ac40218ceb274228420aec77d0c321d245b64125a722232208fc163030a3d94a4b8f4f18e6047c65d8cbd197e094465c411f9e9e31cc1d981430056191426894971dfe150c2a285470dae047c0d993ad1f3a1f2c9568125075a076412381c127d104964f2815d03aa29240928a72823f0ecc18580c7023e0eb40d381e71db50ece6788e8119c90ec632293ad088616ec12543ad99923a0466341858c8a29aa01bc0fb030a00dc084408b811600de81d88ae800f001c01b412f800e04ba1d4c00707f10e2e0038918870f001c3c74383800e35921bfc00706fd0df600393aa86ef001c9a54371800e2ea21b5c00718a10d9e0038de286cb001c6374363800e33621aac00719990d2e0038c52867f001c605433d800e32c2197c0071b710c9e0038dee8623001c6fe4309800e37fa183c0071b290c0e0038dd285ef001c6e742e1800e30ba163c00718590b160038c30857f001c6fd42bd800e3412156c0071b250aae0038cae854b001c6e8429f800e35fa14dc0071b210a4e0038d66851f001c6a24285800e356a13bc0071a9d09ce0038dec84d3001c6544265800e36b2130c00719f5097e0038dea84b7001c6e34257800e310a129c007195908ee0038ca0845f001c6db422b800e3682111c0071931)) (q (ReplayFast.packedGroup 6 0x1140d081a589a217f20d0c303031b3f1c022c1ff014a01120c5d44d030b07fc05280451fb6000203ec42300f905ce01590f880f7132c03d4163a8b6062a086c4670219057e262818482ab0c945b14005864a0012086c19f0825042e11383b481df16a42124045808a03667b2800e815b1d043b84045808a003c029800101de00040569013067902b6056825d057e4e3c958802900020b1c170825b259e0edc1528091031a053a056c0010679014e45b800e808b003c7b28170801f003c0228053015a08e46cc4093a5aa14fc36b864e80a7003c0868045015a024c26884f10a2a35e402980eb0a821b346488a651b09014e01884d109e2144436d810b0c1a366464880430286004c0ce91692266031c825859f0b4a1fdc0e08d411c524b94029409389e2145489285bf0cc605ac6bc80311b0a0c3c1ea809318261fdc8568e29081a38bc9778d8e815b337c022c045021a003c06c80ad02be05540b181731c9605547408cb282e70bc41878511051632d20aac15502c60bc481c87f71c5223247a2403b807637d20b1cdc11c9636f20afc10d001e011406c80ad01d337647258dd6815b005c67380ad01d104be7248e6b258e31ca093c6491e4502b626880e502aa44942df94910e2a198c9bd8cf31a1e33fc368830f007214440278d0b0b4215bc3be80ad0bda2294449928117962f3c66880c7057640440ee41158be64c9c36340d9821a13c4022800f0c7e513428a84d10e7e14f406c8115024e021c0218e811bb618940af9169018e16949cc8d52810f1b34268851119460c3c81c87ff0fee22c47148e491192010465584bf0cde1b1426f8087196d049ea268511193e00a46d3830f1f860a2c4028b631eda4e648b68d48822b513467380e998e63a0467940d9a89a36f46598e811bad021e3129168808b021c086800f09e203a408a86db25aa1edc02280d90ff2392c6fa40d9833a32d406c8caa822b13c407480450db64b543db8cb31c024b3c6f94087821a005c02280e909e21b6c26892d5273e4e5c6398cff1a16343c2d08398808b055426985bf00724e5c0438e350db60b3426d8044821b0c1c0078171021a00040178127033a158489987f70ff638a4409812f022a04ae000812a822b0d9c02383730286045497e823a825f08ac7e18222824f080c17b8e8104a50436192806702e2003c197810d024e0404095c33d2266392c3fd831110264e642fa82928203158408087fb1026011c0a1833c824f049c1b581a0824f158408087fb1026011c09b84d5010d043600782be82030e1ca018366808f0e1c495836680770a34464400f808e134401d800f002204040a1810d02c6049c075837900ea08a2093c04302be050c0b180c70366191461a84f3186e1f646ec8e23259e354c6e6932b222607443b49430821b040401d92b11b4d040600880470076003c64f8c910c8a04040d9864509e6328c5d68baf021a049c6558513093a4eb42ec876f08b1049e65a82f1036600bc464856f100a3db404b814f0b5e076499581d31d6e05cc4598b85196d04360d987d8820313442798ca301570b0401780c70616066c1b986b100261fdc3fd8e291026392400581150b262ad2023c03b001e0cf40a1804702c60c0a023d2b1045500ee0078011008e1b6c268808b09e602ac0a18d7900261b6c268808b014213cc1928067182a366c06382f9259e388c6c78d410a2612743a1803b1e3a038e080926e80270bd435887ff0ff620e4409883506f6004a055c6db09a23244045c64523e1011e008832500ce003c1978307005e0cf41b58143039a011c18892cf1c460c9c14981a7025607440d2830920620d9c30c8373131624141208a24808f050c021836b09ee14442d4863b06b60c9c7c4842b27d21fb43f5830d03823db443980468027004c08640478d62025c8d489eb06ce0bb42b584eb049e0b9c3a58604801f00440078047015600bc89285bf023e198433186670ab215946bc808b05a636141ea8c131b1e30544648f7d100a3db404b817914d23c6c297912e811700440078047015644942df85650cce047c01784d706f24ab46c2830f07aa304c6c78c151b3623242b78805127224947b682d5012e3c6c0a783890eba022a055c0ab09ae191407285450136150c27992472922075401c91250b7e1a2c34392ad010a0204891805901c606cc0fe83b107420c8c093830f05063192093cddb18564f5c61940e38582249a055c4d70c8a03942a2809b09e6491c0ea91250b7e1a2c34392ad010a448c0558c2703f902ae8c18926808f0004183400f801e005616684d709e61b6c09780e7008d003e00a832500ce00441838fa301c60b340558483001e00e426a84f7094e021489182f90221003e05580e3059a003c26a948b0e85003e24181b301c6053c26a84f71d3a003c53482370d0e1ca4093423789ee3a740078a690db21a1c3928937069502ae1b384d509ee00c401c80ab1d39005600a80e701c6083a00ac2cd002a135c27986db025e011e0428545008e19149f14015864a019c0f8820f25ea00e426a84f7004201642548015094d05462798150821b00c408641d5a63a00020dad1e1036a135c06d8379075e13ec0ff8f9f0b7e057495685450dae1a1c1518495024d05fe01b8017001203720b1c02d00860a9c81241458c36133a06ec1ff04a2054c0a281ab01ba) (ReplayFast.packedGroup 6 0x10342a692ef01b224f43528cf3032e3ee46e6804f0e7e14542de8c350a2200bc82581c10c161d2c0818d5281b3002c01180a5008a02ac0758c35224a198c2df85bd02b6103497780f10016008c0528045015603ac2df855921623762055c00b09e2008c02280a5012a213c055801701b2329c0c780230282045e08b804f20be376208bc0231b990366278884f004601146e481170282063c027905f1ba902ae2df84f1109e13447b285110b7a056c05580d9022f16fc89286670ad215340ad803909a213c428a873f0a82376c34387710d164fac042885b071e0f14501811681b30364078cceb1eba1f0467840d98b7a16fc2ac80391eca30d4858819701b2372c6d283db009e00c422081028157031c1858e5710de06fc20540958086008c651404ba7c60c8c1cf85708017029400580170046010c049833d0072011407884d5012a08740258189005e063c193832f11920bc4801404b808a008c05280f10086024c19e84d50016005c04a830f00961b4415f830909ee210c31c80ab065d02561378141031e0c4483f832680970d9c232804a8017024c0118043067a00e431384d5012a0d9c02280a501e2060410e8189001616f4023817083130bf42ad4095812a05c20c0c02300860cf426a86270b7a029402280f1283905fe0e79300812b0c3c179809524fa010495a4159832e189c0e786e1216202bc404882f0b0902be28881cf101a1b8204ac19708ca0bcc04a927d0ffe1ff4753882f0671002e057851102b22014403880910ee20bc00540af8302065c1aa400b903a225c7b6862702fe070c05792090586161400584b304c105fe14784e106a90566464820523a9053628a814c81b316fc2ac90b11aa221342858dca80874ac40218023008a3612021c1591eca03640ac804302fe4ac40118dd7007a13447b886f90e2a15a42a68663004630d40ad840d031103660118147014a01a402280eb01b205620bfc0a50b7a05fa0c4c511028e189c0c480231aa6189c01e8023186a051c2888d87018e066484c818b0382040c6ec85150e7e17ea0acd2b10127008c18140438126010a06cc4d1209d010e0218023008a0364957829e81b3008c288814708560c3c1814093a0d6023c05280d880a713c42898092809b1b5c327895f0c3618cc3138e028047008c026906b00a5040e26886f91ee2198c33382810ad2153c9ca4047808e0cba02dc6dd02b1016626285130206211a011c8b700b6008c0268053008a144402c8cb3193e00c488487f71c5238941648c85006244243fe889b105e189c0cb82670ac20f8c81f821f0b92031c1b7846102271d4c17c941e80b70134011832f0062014c28882bf22121fdc7148e2505920a4c023c031057e44243fe882f0ff6204c3138197011e05042b08cd722d2085c02380f70b3e4192011c02300b6044c27984cb0db6144c29e860d1e2602843a48015009a014c0228153034232d40d88cb704ce1df40c786b108b6267a0d8c053039e01343fe882f031e490a0d0c0530a2232d465b84931909044e02680530db600540898119808a020e6558267196a013c0c7905e80b7008c00a8c9e8047144402680530362008c19e84f7064a019c01c84a30992016c98692bd059a198c333823f1d6a020c2b286fd1e3604dc08c82f924de0f74a2982e68233004c1b34023809a144402981b1067a00e402684f700a60114052811909aa3e7c253802300620682011c2f907b63adc3a19229035a0eec01180fd025a0c5c3b485d10eda0ba423681fa83430c9c8268292823313dc0268053006206843fd88130ffe20e41b382f51f3e198408c41b189ee0c94033822303e200e426a8f9f094e00bc33186670ab215940c781411efa1bf404887fb10264154087828f01ee002c1f2931f209506861b3837d233d03b626284f123ea105c2544053809a023c0528052809b03b401e8e45009a011418380ed007a01a405281b10d7a0d9c0d081d1116e0cba0e8c045060e04e43bc87f12471068607680a5057e05fc18282b4831b40c41c287192309061e0a9818481db061c7b28045009a029400b8187031a01a40768627028e16f4034815311f6064c32a88e50e5e06fa0c6c187008a3d941b1418ba0b63eca0c4c18105f5061e02680a5001e051c00b8627008a01a40a98189030a010c0c38561032651e43f687f11a16225c448873f0b9209fc3d38d0e831301a40a980a5002e16f402180ed11f623d47b38655098e1fac36c826128c623f20c2c16513c627ec29b88fc82cb1b349c685350a7223ea084c5152159013602680590dee31ca02cc0e7008a13c44278108809b0cf48488170808b02940ff8045011e00dc2de818509ea037c026818b007a50fc0c480c7031a134476b86f923a2199c2b4854b00f601640b281151f8620144038877258e36c4153808882cb4ac46ec41158342373202cccab190a51dc65a404d808a3e540c28035080a5244373804d09ae0ebc06391e102f213d482080a503fe023c01b80e5031644942df85331dae199c8188281255a056c02c85690f0e1bec15d838f0e6e04542d0860f03a2357c0b28df683a315bca3b8d491ae20dcc3ab8b22834351dc6a94115831602946ec8dc11c0e0c3c1b9862508ce1d5c08a823d162506160c281a125620cf20e6c6cd0da200120cfc19f02e5062e02281a5039a4ac40c5833c839b)))) (q (q (q (ReplayFast.packedGroup 6 0x13141dc409589e6175a046c32f26d20afa035d12509a2499a005c1c500030afc000909b0015011e635832680170004005817100d600ec023802922161fec73f8f83064d01ae00080950c4e065c046814100d50256000800b060d0236066833c80d750dc8854047819a31ac134403b98d61eca017c2ad187a09ca005c00b069a4ecc066802f06ca0d541bf88d3057900be066833d033a3eb41888561228a244444c86f50509002e0058c3b27660e1c066802f06ca0af48618260805f03341f380d880170e1c9d9817101a2033418c8fad067a0c441c1860f064e3fcc0e08029017e02e4275802105ca0bb404b802f0fed000615f83030002011c01d806b001606a471f400b80020c1c005806b808e00ec04683070c4e0a4c2f581708077011c18381410c4e054c19e802b032601ac04a87ed0fe2204441785f519ae3e14927829301ee11840e081a900763b4c326409580560252035c06b0017002c0b840dd8ade28c2035c0f501f1011e035830702e2048c1b38141067a00ac02380959f06158c193406f93260ffc515406b86ce0ddc181836712e60c1c313891e80030afc000806b00dd022696782bc80df212c0b8406b82560002017c873012a0c42000c02f057e00042b6817080030c0c1b3800112e60cf476587fb102600fc2b0900d033e0c9c07b8ebe805f00bc15f830306ce00040b884f900de00f419e832f054e0c9c04487ed1ed500be1b38001011e460c1c380dd005e0bdc12982030716025c15381430ffe1fec41c8e7f102601ac03640dd800203660478101065d02f623584650eb502be0d491e08157036c8a740a586ae257203dc4f9007a4fc48fa8667216e01ea04ad2c7064d024e00d80ed0259021e00082aa80a7039477b404f8cc20a1a026c143192500ee10089830076281a023c6270ac2064c3f687f1112e204441785c90006100c7c240458322263a021c5590b7d00ee09b82131346291c1068a0a801715840c98627028245a481f91330016168c3fe825d105e226c8b0821f0756172201bc6330309008e41582b71059003e31b85a91e02498a005c5bd008d00160228005014a003c01b808f0015003e01d80232146003a011c00f0076010c8f085bd008a481c0dd8e1f01b647cc27a8023000a361418780a5224a16fc26986630cce40c40ad82811cae15a437d854b0a9e35e46c780c706e601346cd856f15b2012c16a80850eba4e52026c14d0e7e0b5c6cf875715bd010e0228005060d00ee022800500863242007c045000a0294005c00f1eca0c1a004c9090a7619da002c005009e16fc2ac800b23c205e42699125008a002418784f900463d940da8053009a1b346ac8dbd0a2a00cc01d8e00809b1c542b491e102f2387c17680db12c2013436b893d25060b5c90382a30179014e0058f6523c201148f980090c4e05041b680531192202441788c50107481c06340538c4e357c6d881a9018e231498a8138809f00140058043014a3d9406e8cb30016001426891d1007a1be438a80a51eca03742b4854d0a96156400484f90086189c0a0819300a632ac02788c920ba202465a882f0e7e458465b4053861e144428984bb22be12f433d866f0cf21a940208e49100a202c4048897116220bc2e486cb043e45843a9877b08c21f5465b4009812a002c01181b51bae025400591e11c3e16fc01181b502b644947b2804523e637346d380091bb2145439f8d2f1bb646649419207239e031c818811b06e62c4a004c11502fe06a445080c7102204e2002c0050126014c00584f909aa3e7c00491d10e2a198c0b182810ad21bec2a78327057e2324404882f009e0504288862703265114462821706ce070414981a907f5014e021833c800b020c043830f001613e40118045014a428c26a8f9f0012474438a864d0ab215a42a5800500a6013c15f814128f20c42029c25f04ca014c139400589aa073434193af13ca19e402580050c662bda043c00b0086008c02280a501e6054c0a082ab1ca6186c0e788fb0216239a041c00b00460a9402180230476428c26a822b0012474401982f70ab2064c01d4053832600cc01dc14120a5002e00580530b7e449438a80a50106005c2de85690a964bbc01d80ab0e7e33fc68788c90282064c82c91608107002c05580530076020c89284d3079214542df85591eca021c05788c9100a3db4408802f0282063c826810f012e03dc0aa813b271102be6f98c471892159411a40878b7e449438a92ef023e15cc2b44083a24a16fc38a85bd0ad2152c9778f650e7e40ac0cb93811bee49f403ac141116a458201dc00b00a602ac052884d0076005c03a88c9100a3db40278f6504f23704017818f255101d66fa81cf0dc2063c0f3403b801602ac029884d007601d2026c04d12c101d63138d0b19fe15bc057403b82b200ec7b28dc080a7002c0218023008a0294075805300ea13441bc8cb280eb014c0228023014a03ac005804318e61454278804300463d94268873f193e021c2a040538046029402280eb0016010c0298017196601d404140538016134401180a5008a03ac05580430b7a014c06c8c6d18e2463c09740d980860462055c00b004630d402280a5015603ac2df80d9002e03c428a8dd70c6e03ba078c023109a05040c7811681b3002c01180a5008a02ac07585bf224a198c3338039186a13c42de815b0ad2) (ReplayFast.packedGroup 6 0x3c648873f001503160cf83810679022e1c0811880f71344045407980f2328c84d819e80f3067c03c80c9067901e603d80791f22046203dcc91001601e67288079193d00de368803680f3067c03d807909f63f2c0ae8c91229a002a03dc4d1067901e64fe8e530232067c03c825d0602031c0c681bb06e6051465a8119033e145c133815300f607244e78caa80f301e4a1f80c680f30464087800f033e32d403c8cb7021a184c3be86d110ca236c94040798a2e1b5c952400f818a01e400781a5030902461058188801f02440ce800e812301e40848029001e031431f851501221fec40985610bea05cc0c480f70b6a077c39f942e82130314a268079033d003e007873f018902e62d485151d8618242a58474801f031403c863f025a13cc084800f071a0e5c376809b02c61cdc3c487b707da08b4931400f8c7e13cc28a85a901e2042476187d9036602e4094857f001e0e7c3c4412d80f20662094c331048903160918079818a01e42ba40c5818a01e428e81190b5218ec752912f09ee1d1c3c4839f1d8201842bf8e6d0bae11f419840c5855e046203cc0c5123601e40f2864126e61474062812d023216a477292852766059c18587a3037a1c3c094841d042104a609483bf1eed06f60e88079018a14740f281191dca4ecc0b387a306160d9c2d492850c823b7c0de8e1726da007c9bc82df225d06f608c81bd07d50746062851d03ca04642d492850c823b7c9b9848d0b763ddc0f784f70f3d06f61d4820904661ef42ea821082cf07940628119025a01e40d9876d090e176c94991231cbe10ec21a82d51ec104b606281e50c82445408c40c58c821b5c278845480f3079432093730a3a0314096930501a6466c0f79485049a3aac1258167250a034c88080210032007c99881ef0f7e0a5c03c8e51077e09f416a82fd152606f2096c0c503a2079432093730a3a00fc08c8edf1f4a1e0c0968f4701dd04b62a5812d1cda0e6c02e86ae83a3046427b90fe818b07943209115018a44040698118818b19040f2851d0c06139430280c5004216c42d98e97222a451c9b981d105660baa0e8c05d0042006405881d105d23fd41b486650491074617e811908aa1f1c0de824a818b006406291a2839f1c243b841cb844a332a0e2c4f10e91070e4d886891355013603481470099065628b817a8323145c276876301da182a097c1c7025d05b60ad8f80829b145c9364149938226fc2c589c2828b13d428b81ed1526053416f80be820f145c064914e8087010c8ae4087810e041c1554125824a0a7a09cc45d0f15041e066812281e703844a087ac8187144c22c4095814218dc34589ae80fb134c70a85150d1602aa037d3bf122d01b670f812280a31d048cc40458e2202b2018c4f30bb2109c04a402b80621194005806902a6051c1f48191131e12544b6898500a2262c0158491089a113c4c6898907ee0cb44ce87cd133100ae018800b00d2054c0c8814707d211944c7896d130a0a9c028811911ca03cc38d849500561cd44cd804500de002c2b280630afe09944ca90790b1608bc31c8996808b158408385910b0e080c2638997132a18e42c04031801601a40a983e9045606440c691c8804b002c034815307d2486c1a7802508ca091c11540258016051c022400da4024cf2005c119004a00c419e800b0ace159427b8123001a0d9c1b594430b5e0f6c75b8f1b051202dc96c4025804a0cf2018c33d001a0d9c08c81ad004b0464091800b288215942b380250a361202012c11902465104005836b05260c9c40f8509028a0c42006c33d001a0464018802480674d1412b40318682048a012c123019a08ac005802503f206540fa81f1103e05541174025824607fc0a4400d823207fc19e8123001603340068139006a030c27d85d5013e01f415483e904ba002c20e812303fe173c02a802505aa2432012c16d05b20092006c25d024603341f4830b07d20974005841d024603340068033006206542ac80970ff6204c0a08834806700341f481ff03c20dcc0eb846507fe2a62006c3e905820bbc0f0400386e6064401982ef054e04fc0e1800304d61de400687f100d9070e09f883710721de43f984b4836b26e47ab89ba800b00145f241b1800a2f820d0c00517c5067e0028c7c8333001469c4193800a34c20c5c0051a4506260028d16830b00146604181800a34ea0bfc0051a5105ee0028d3c82c700145f4415585e6186c48f400b800a0554005415982b226fc5638595157905660ac89bd0b1e2b020acc5890b0e270a0aac03909ee0c4a07fc3a70a3a03fc2f8413b8276053c1b1413b82f6053c1aa413989f63872097d2f1217d04ae31381410066158414a4123800a071208fc77d0a1a18849fa4119800a002a06ec54501ce03742de8069002e0d4206ec005014234ea00bc0050236043c27986cd0da2028408c811f0a8a14f424b80db09d2005c2ee85d91a4634f469d8d3119821db40638195255a186c06e4017821e046c36684f3023e14f427e854501b6125c08c80a1002e00142798d231a7634c4421861b0ade34a445481411a2e004c22d411f800a1b443218d3c823749e408b41198c8a03942a24117800a34b208ac53516c9043e659810b800a34e401c84d503960afa078c0f109dd04063688a8e81e311b430080ed8b6612da06cc6870cfe388432f40b98a26)) (q (ReplayFast.packedGroup 6 0x45da035cc6b0065011e023800280c3426c001405f80e24e7479c405b8efa15bc08a93d680b310b41e74053940227fc3cc89d68023000c00a80c91ca6000c007801501920044a1181ba808723f4479833711d1005e2c888fe802b003c00b80150286010a00bc02102a5005600a800f002203e200ac003001e00440dc8cc5019e01e40a98143002d0046001800f03da1d7c2da84f1002a0044025c00301920512021c02100f101061c08002804349e400140118126004200bc4d11321005600185b5236207b428e90ed0c16064431e874b1e6d0046378940c800b000c0088001000614740f680048023000c0088319069100460018131019a01e428e85b503da3b143af800f003e0064010804100c2017c02e809d281a05dc0bc81ad002202c427b8271024200ec0a3881f04b20b7425684a70b561a247cd83530aae118423d81290c1a087c0b8882d0052410a008c00303da14747df400581aa3efa001c00300b60014008810a800b048c001873f002e061400280030246005428a800f1eca05ac0bf818b02f6045c03a84e0802f000c007818b000a01b409184d70006145405586db013613d4775863d0c1a036c01a8015001e00441e491d100fa13bc2ac8183010a0b74057813702060a8c0e082191056225c2e4817b0eae020a002c05b000700440cc81810c1e048c00185bf0022449438a85690a9e21343748039002e061414c81930ade048c001884d032616fc9568e3b022e3d940bf80050362036c00891250e2a15a42a4815b0106508c1b9818d0eee2c7458f8b230ce21d5c3ac875502f61fa432486d7119a062c59080bd0d6a2c342298b24802f000c30785a10086048a00ac12302f206748f081848023048c00884c50a2600540c291d110ba068422c4015824601ac008884d00a6054c00a8079028e131428984f3002e05440bd81810efa3d940c7811f02fe062400980c70e92031200bc123109a023c28984c509e603ac2a0815f013619e402c401580a6062a008c01100f201ac0c992cf030100460c9806b024616fc956850900d6048c00a81850022060479d861b0ade22a40c4401580a601ac0c0856f002a186c0c5401580a6062c09184d3224a16fc0298141002e174c2ea89f101ba2e0c7b2801501221a1c345912300ee012c5438b1d15ea055c19582151585005e0c7812309a616f4518801701ce241a00bc0690246005c519853b120d014e02981230c8a13cc0c98513098a14f47d380530326048c32284f3098a144c29e809b0ace030a029c12309a201ac0c080df03fe0044257807b024601ac2df92ad02461914072854300a601dc2b7808f01c225cc0728f6527260c2c053819481c3039432281b3077a0ec49eb819480f7048c36d807b0245037e9678078818b06b44cf40918246135c32186d701b901de08d812280d7048c28a86370b523b0c02d84d30142026c03b405b8246000c0cc805b001e01e47b284d102a60de4050806b0cc21a2c08b814302fe0a9c0e1405b800604c40cc4003800602440bf40038006016c0c08e4b0309016e03c8003030a00a4007818b22121fec73f805b1f06064a02dc123018a045c2788515098a016c0bd800f031601e40018185005244243fe882f032e031408b8f8508d2031c23081470c5a226c2b0812b207e17240c4836f0225031603c8003030a02440bf80c520721ff441783250246037c075818b2556065c0a391fd0dae05ea06fc003030a02440bf82f1001e50140c040c5a0721fec73f82a71f0e064a048cf650245000e04881231ca6038408b803d24aa062c74d80791eca13440bf91d10ab20c0400180c6812303140d1812301be01e401e80e3022e39440bf82a70121038e7228122818b01e4062818b018e048c03c80e30dee045a071c56100063d940bf40c582f206bc0d48189031604fc09185bd0ac217d440d8813030203cc416811722c21cfc0bd4079833e01e40628cb301ee0d6203cc07918e50316071833d018a01e46398ca305e2061a071c33d01ee01e46398cb501c6321445e816481c703dc65a8baf175a0314651807918e60cf42798517021e524c2d78c911e3a063c30d891f018e3ef40718742821f0cf407b8cb509a203dc09784af021e4ab40cf8517029a15bc0de8c9102a6099c30d88f913e614ec4f8412f995604bc08781230aca159c28d8371090104be0978c91098a043c0a6819e825f03dc65a816702e6144c08780f70aca13140cf91c3031e04bc2be8155190a031c0d68658837b043c27981670d9a1b4429e8643196d05ce0b98c9100f20d940c29495021d06962e691b082e703dc03c8c710c3607fc286810f06ca13cc0c28517173a15940a0815302e631b426291c30ad615f44548393074631a43f085af25b20b7c21f4173821e01e41b284f3030a145c07b8c71095e15bc95689f10c8631d43a4877d13ed043e03c8c73034a043c0cb8c91029e05e408c817325461c0c0ed801f24d10696087811902ce156407b8cb51fc2227477784e1030f3d9464f417380f206740c24167818a328a0b2d4951921058e0c78996825b3f7c736410d8c6e41dc217821081ef003c648800b01ee1b5c65b863304ce054c0b2410987260e7c1d18a03043503de0628ca3001e324400580f7196e1b440848cb30c6e099c0a9943882130314651800f192203dc65b862d0da2002c133818681ef) (ReplayFast.packedGroup 6 0x16001805101a6449428b84d10df2211c00c80270182001439f8f130dae056c88c815300f2050c22540058006134442386f90032145c01380c1002a47e4278912500a203240698f65001200142b385650082054c710804506d200ec48a91b0808b00041718ef906160e6c1cb944903ed01061d28058800b1c8c88f838d000a00ec96c4009800613c428b80150e921be400c802701820144069912509a2211c2ac8f6501921ba4140864f1616011404d8009203e1a5488f870d14260f1c002856900da13bc0208aa307b60b7403881f3142d0106327815300f206fc0b483e91f320bb4020814300a6011c50287af13b9011e3cb87a513b50106327804d00be01ca004c00309a2005402880d30c9e145c42386f90032009c060912502a603240238009008206e2023c0030c9e3314020c1e91ffa2792004c0030a2e13c42688847002a0144069864f008a2c2c3a4912502a601e4004804d1321005600180510192005400184d1108e13c42b2856700660284138872901363c6a013c00309a2014427885170166009c789804124c603b4a4640418006145c26880271e26211c02884f10082011c030853b0b964f2403b406180060104023805101a644940a984d1108e4ab42788b0b0d5603644f240478006145c26880271e26211c028870700ee026c29d804707220a4488f869e808f134401388471eca4494023805980020e5416888c0808f000c2b3856509e2145c03a8a708083000c2688847004e159c2b28517238651f424040278006000426888471eca014406991250dd201f4013853b0c9e0104383829d238601ac509839305a21a8a020c0010d3a1a64148873505a1009e001807d0df2134442382810dd2056c02880b3004e006c7b280d30192449427885171e462c2c731809b0082407c88f870d1426073c1e3806d09de0b7c16b9395041210cc0dc8cc50bd10106366815300b2011c0bc81bf13ca0004731830d0ab201e47fe854b07260e8c1f791ef0ad20b4403083db0e32381c21982ed0081011e00180010136398c14086e90166054c03c83fb02de1c6438889e51ffa0fbc02382d500c201c4026837480b3000c0a981b9198a05b4277832105ae0b7c4f2854b23de01640388a1680fb000c02880c9002901de34e86990796447a028c4d11c2a01441bc801480a3000c28b84f100ee134442385410dae014437c80191c36026c00d8e151eca01f432785d30b9613bc01d82df074e05d421e407d8006386c28b80bb0c8a1c0c118822702da13bc16f82d7086e01c4429890280f7000c72985d313fa003c537822702da4fda03bc00309e202d203ac00309e200ec0d24073936a26bc4d689a70bca035c223407180021e8a036c54d1efa15a2035c003098a45947fe91c280cf000c22f8139017d019647f88fb0b1623e2030c5f300c21ea43ce87b516b5018603087a50f5e2e6a030cb570f2e2d62020c04100be01842f94041800204746ed80410675018630986211b31017e0008ddb1c0e0a9c6bd8dbf015233a202cc001086e4c9421c4047800602cc9344041908a3db404b8d0e805f000c4c0805e80471df402d87a08003000c01192db0006008c7d6800300460464183800106220c94167400180060004149802f02fa033403c80290b4e3cbc0e3839c8047008c0208311001e011a019c0030a2e18dc2d480f08047000c01985a7019a01e40208327258e0e6443d83090fea1b640018119008e191c24780cd00f20c9c02480d106d60c940338fb5000603440668079005e00a40114033800600041c08292805f000c1c0802e806300c402c402f80c205c2011c2a105960ae403981e31e5500161c9906e8003010408c800304f6008c001805f000600cc0008005005e0d1c0f4857d1ffa1bac379806528561dca017c003063200ba032c00100820014329806c805f000c002898100020104329851b005e00cc192806700e23d842be8ffd03d6382c03586750fc20194036c4f71b2d019637986eb00021dcc032847e80d7000c2638fde80cb1bcc37587731d26256a019c08b000500be0358002801b00a400640238082011a000c0410232000c84a8041019a01940a0800109ee00bc2d78005064a019c03c8171062240bc0c78033008e01b424281ad0eda501c01184571ec20d1c1a187751ffe0f5c18d811101fa098c3d840238ab207040118f2880db01b4306800306ce033403c909b02e248141be87fd105e085c0e093c5008d01b6001836705da19b40b882f5008e04f4197406580020104183403b8ace2182017c0030b5e0004192804100ce00bc032833f0076146c27b912f0bba17643b5886080cb0104002800100c200bc188861b0006033403c814702e2054c0b1402f80820004017830680bf131c8e1402f80820014017861b062100be0018041019a01e40a3802f02d207040d683670002054c0bc8061042e2754415882d1eda204473f8171240a3d9c1f98064805f00bc020800100ea00140238003064a019c1a38f61063a0c6c1a2805e805f000c02080cd0002054c2d7800500f201740f480fd026a01b47ff8077007600bc2bd81470c3644ac50089f906321b044e44077a78a000a03ac001000a010400180cd02a638e400180cd00f200ec01781470c3623ea000c003008203440ed848f0002069c323824a80e3000c1c9839f03d225fa036c00303d2))) (q (q (ReplayFast.packedGroup 6 0x94183400386ce13dc4d289850802103c1fa89a91366269c01d82b105ba1e44001806e802700f427b80a30013018c0d58179001e00f493d8851001206341b3800b00ee004400b856b0286008c232802100da00ec2c08e6d0c7200c41088099002623ea00bc851001e13dc0058077002e000c0d58179007a49ec004818d06ce00440058143004611940108047003201143e787d100ca02640a44023828635043d98073041e03ec02483f0804326ec4e5809900460dcc107401986ce0044037879108ce00ec4ec4017801e002c03b8017007a0b6c04c82d700be012c27580270016050c93d83670022217400c85650ba600840118065078e01aa010c92f067e3c6a00cc099035647448c286890d1a1a440218731039618e402a4017801e002c0a186ad007a49ec4288009031a0d9c27b8077013e005c8e891850d1a0562007c00f271e0062007c00f000a002c01092cf0621008600283268033019c002800b002205c419782a705e2015c1b38019000a003c188800b259e0c9c48d84f700b6093c0224019800a002c27b806702e20cbc00882a705e2015c1b381b3001e0c449678327003201bc3c884c700ba011c3a489810efa01640a78a3e801700e427b800b005a00d400785bd000a004403a8021094e12a49b4802900561594029868b040e3834030808d064e05c4178856f008e002c007806f00421df430c8791006a2dfc5628b8702c2174412180370e9610d2005c005001501a6044826080af066c0a5404f857a09b41304035806a013a029c6850cfa12a2011c01108ca23ca00ec023001e00741b38143009a01dc013805705aa001c4754031801e00ec1e3805300d600c2026c069009901de0348152806701a4019402b805601e2014c02900f101d626a8078807300e403c4035806a01e2016c02d00f1005e1f4801680e30074077406380c601c202dc05b093900360068010801300240084047839a0042003c007002100c600e8edc805700c403f402980620202010c00f010d005e04c81ab0baa27144db83f7080606d2009c8f91cda47448c288f70d1a005a005c00b060d00460028046801b0f541b1400989ce0cba002c00d000a3d94004802100f2198400980110052065c88487fd105e051c87e85df1b861cfc7258dc080030004015407380020492001c27100050096000802480c7018c00140718ac6000a037c001020901b6000871a80d7000413a40679f96000a030cfdf0005017e9ac800280bb470c001405ba68a000a02cd36d0005015e549800280ab0004941405380021f12028c8690005013e7688002809b000407a404b80ba000a023c0010605011600086de80830c7c001403b8002125201bc001061500ce00082d080630154001402d8196000a013c0bf0005008e0f68002803b147400140198a36000a00ac0b70005004600180130b7a0014268800903fe13c428b801d002a3f7c33c853d0022193a00ac0130b7a004400184f1000a199c28b80130b7a007405680090c4e0034010807900320a9c016801509a207fc327805716161a1c34581c50d35007600184d1003200747ef873f0012008403c801519fe435c685401d800a19f4268802100f200341538009004201e40a381ff02a626aa00cc0151eca339a009c0151eca004c673800d004201e415380030026003400a800509a200240ff802100f2145c6848f13028e054c6878633012a342c9678cff1fbe071433e86790201004e01080790052003400a80051eca00240ff866104ce00649c48dbd031e025c15380128033000c010800903fe099c0a9800d1eca134428b8f13003200dc6e140198042001400481ff04ce01e4014800d0cc20a9c1788ecb00271ffc96987fa801b000c000800d1bb61cfc28b84d11e2600540748cf2801b000c0008791002a3d94268800903fe008403c84f10a2e003400c8cf31b4e063c09f8013018e007401181c51bb21df408f8d53035a054c4cf40238002000c26880051eca369c278801519e600240108079027e004c06385170cc6199c61a8c371efa13bc0ff8022803b000400184d1000a3d9400a800d0032369c2788cf30012008403c813f0026031c28b86630cce30d461b8f7d09de07fc176803b094e006c00e87431aa6047c6ec80a10c6e1f6483b80ff02a61a1c3458031083e3d7c1714023814218dc01981530d0e19e405c8109025a043200cc0011bad003600c85610002002401080790b7a00340088dd8803300046798015800600240ff80c91ca6134408386d709e245348e885d30031002600184f10a2e0054069800909a2498403d91d08013000c28b84f1002a003c06984d124c21924033800506ba1a1c0a6802100f200247b286670d1619e40568fdf0392008c0138cfe804700043668041008a0a9c67880231bb50116672805b19d1010600087ef19d5009e5408a85150629ec3c9856f1c0d0056001802701920052013c00309e213448a685170a821b5c00a815d0033193c0258182802b008403c8cdf0013000c00284f10a2e002400a800f01a613447b28667024e49841ae814d0d0e019c056860d0d9a19e47ef81c9014a01bc4ae89630c960a9c2c38e07044236ca00ac00500123d940278d788013000c00480d300290026004801580023612004c003000200142788517001e13440938541029a37646ed86791bae3f7c2d083991b99) (ReplayFast.packedGroup 3 0x13dc17e8255036e007402388fd271e43fc9b481330ba61a4c03240138b7a00dc1f4842f0846106c214890111e623c447787050e760d8443188d50ec1000e0058001001e01340a184f700ee239409d85af000600dc3a18fab1d6e006c00f805f05ae00542774003801e002c000804d028601dc176800311ca04ec0288307031e4e3c0274003801e002c03b814300020134472800300120d8c25c938f0f650026005800f000201dc0a1804d11ca000c09d8051031e4e3c034400380220a9c0fc818f00e50006005800f028601dc01e927b06ce21440c680130012005c001800100e5005e00780091ca6214401e927b06ce)) (q (ReplayFast.packedGroup 2 0x560058001001e01340a180770022000c475800706ce004c00a88fd013613dc34b868b0d2a1a0403084a50aca174c038918a802b0ccc19a832911d223cc47683c3008200ca009c8eb002200fc12a801311fa0cd447984212441004e01f866b26d21a5c7574003801e002c03b8143000201340018013007e) (q (ReplayFast.packedGroup 1 0x13400188eb000e00341b3801111ca002409d80510e8600bc0c7804e80230004005800f009a050c03b800311d6001c1b380110026005447482a7065d) (ReplayFast.packedGroup 0 0x1408c8005001e002c03b81430002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29623 : (runProg 6 (evenMask 217) (s29623,get4 s29623 0) p29623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h55 h74 h85 h98 h108 h116 h118 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z5041,Z778,Z778⟩,⟨Z1512,Z6294,Z1512,Z1512⟩,⟨Z2429,(R (R Z7834 u54 54) u118 118),Z2429,Z2429⟩⟩,⟨⟨Z190,Z3665,Z190,Z190⟩,⟨Z932,(R Z5379 u36 36),Z932,Z932⟩,⟨Z1644,Z6767,Z1644,Z1644⟩,(R u116 Z2680 116)⟩,⟨⟨(R u65 Z450 65),(R Z4749 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1129 85),Z5579,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1960 37),Z7008,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z675,(R Z4903 u8 8),Z675,Z675⟩,⟨(R Z1356 u74 74),Z5820,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2221 u108 108),Z7428,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,Z5116,Z804,Z804⟩,⟨Z1538,(R (R Z6389 u54 54) u118 118),Z1538,Z1538⟩,Z2445⟩,⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,Z5439,Z989,Z989⟩,⟨(R u98 Z1755 98),Z6821,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u116 Z2698 116)⟩,⟨⟨Z534,(R Z4802 u8 8),Z534,Z534⟩,⟨(R u85 Z1188 85),Z5628,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7077,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z691,(R Z4927 u36 36),Z691,Z691⟩,⟨(R u91 Z1389 91),Z5974,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z7504,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3272⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z821,Z5190,Z821,Z821⟩,⟨(R u27 Z1558 27),(R (R Z6524 u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2471⟩,⟨⟨(R Z352 u69 69),Z3859,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u116 Z1028 116),Z5478,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1815 u97 97),(R (R Z6898 u54 54) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u55 Z2824 55)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4825 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1227 u8 8),(R Z5714 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2060,(R (R Z7304 u54 54) u118 118),Z2060,Z2060⟩,(R u121 Z3136 121)⟩,⟨⟨Z724,Z4959,Z724,Z724⟩,⟨(R u91 Z1424 91),Z6072,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R (R Z7558 u54 54) u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z885,Z5329,Z885,Z885⟩,⟨Z1606,(R (R Z6680 u54 54) u118 118),Z1606,Z1606⟩,Z2541⟩,⟨⟨Z395,Z4093,Z395,Z395⟩,⟨(R u85 Z1086 85),Z5521,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6950,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2915 57)⟩,⟨⟨Z621,(R (R Z4864 u8 8) u36 36),Z621,Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5764 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7369,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z3183 u54 54)⟩,⟨⟨Z755,(R Z5014 u36 36),Z755,Z755⟩,⟨(R u85 Z1487 85),(R (R Z6157 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2381,(R (R Z7702 u54 54) u118 118),Z2381,Z2381⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3386,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z784,Z5065,Z784,Z784⟩,⟨Z1516,Z6318,Z1516,Z1516⟩,Z2433⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3692,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z941 27),Z5400,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,Z6781,Z1649,Z1649⟩,(R u116 Z2685 116)⟩,⟨⟨(R u10 Z475 10),(R Z4765 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1138,Z5594,Z1138,Z1138⟩,⟨(R u55 (R u37 Z1970 37) 55),(R (R Z7024 u54 54) u118 118),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z2973 121)⟩,⟨⟨Z679,Z4907,Z679,Z679⟩,⟨(R u27 Z1364 27),Z5847,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2227 44),Z7438,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,Z5127,Z808,Z808⟩,⟨Z1543,Z6398,Z1543,Z1543⟩,Z2449⟩,⟨⟨(R Z323 u8 8),Z3757,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1003,Z5457,Z1003,Z1003⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6848,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u55 (R u37 Z2714 37) 55)⟩,⟨⟨(R u91 Z548 91),(R Z4809 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1205,Z5636,Z1205,Z1205⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7092 u54 54) u118 118),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z705,Z4941,Z705,Z705⟩,⟨(R u91 Z1393 91),Z5998,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z7516,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3548,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z826,(R Z5269 u36 36),Z826,Z826⟩,⟨(R u27 Z1570 27),(R (R Z6592 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2481⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨Z1032,Z5491,Z1032,Z1032⟩,⟨(R u98 Z1848 98),Z6920,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u55 Z2831 55)⟩,⟨⟨(R u44 Z584 44),(R Z4834 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1238,Z5736,Z1238,Z1238⟩,⟨Z2064,(R (R Z7317 u54 54) u118 118),Z2064,Z2064⟩,(R u121 Z3143 121)⟩,⟨⟨Z729,Z4972,Z729,Z729⟩,⟨(R u91 Z1428 91),(R (R Z6089 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),Z7654,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z901,Z5341,Z901,Z901⟩,⟨Z1622,Z6715,Z1622,Z1622⟩,(R u116 Z2582 116)⟩,⟨⟨Z399,(R Z4735 u8 8),Z399,Z399⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5537,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6958,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z647,(R Z4876 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7385 u54 54) u118 118),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3194⟩,⟨⟨Z761,(R Z5020 u36 36),Z761,Z761⟩,⟨Z1500,Z6166,Z1500,Z1500⟩,⟨Z2392,(R (R Z7731 u54 54) u118 118),Z2392,Z2392⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z793,Z5089,Z793,Z793⟩,⟨Z1520,(R (R Z6337 u54 54) u118 118),Z1520,Z1520⟩,Z2437⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3727,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z5415,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z6790 u54 54) u118 118),Z1653,Z1653⟩,(R u116 Z2689 116)⟩,⟨⟨(R u10 Z482 10),(R Z4785 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u55 Z1167 55),Z5605,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7054,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z683 10),(R Z4911 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1380 91),Z5851,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2235 44),Z7462,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3475,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z813,Z5165,Z813,Z813⟩,⟨Z1547,Z6464,Z1547,Z1547⟩,(R u44 Z2453 44)⟩,⟨⟨Z332,Z3824,Z332,Z332⟩,⟨(R Z1015 u52 52),Z5463,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1786 u36 36),(R (R Z6860 u54 54) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u55 Z2808 55)⟩,⟨⟨(R u91 Z557 91),(R Z4813 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z5661,Z1212,Z1212⟩,⟨Z2047,(R (R Z7142 u54 54) u118 118),Z2047,Z2047⟩,(R Z3074 u52 52)⟩,⟨⟨Z712,Z4946,Z712,Z712⟩,⟨(R u27 Z1399 27),Z6026,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),(R (R Z7536 u54 54) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3568,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z830,Z5285,Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z6620 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2485⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,⟨Z1036,Z5507,Z1036,Z1036⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z6929 u54 54) u118 118),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u55 Z2868 55)⟩,⟨⟨(R Z612 u74 74),(R (R Z4849 u8 8) u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1248,Z5747,Z1248,Z1248⟩,⟨(R u121 Z2102 121),Z7338,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨Z734,Z4984,Z734,Z734⟩,⟨Z1447,Z6098,Z1447,Z1447⟩,⟨Z2367,Z7662,Z2367,Z2367⟩,Z3310⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3620,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z908,Z5366,Z908,Z908⟩,⟨Z1630,Z6726,Z1630,Z1630⟩,(R u55 Z2606 55)⟩,⟨⟨Z403,(R Z4739 u8 8),Z403,Z403⟩,⟨Z1107,(R Z5547 u36 36),Z1107,Z1107⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6977,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z666 u69 69),(R Z4886 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1321 10),(R Z5782 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2188,(R (R Z7396 u54 54) u118 118),Z2188,Z2188⟩,(R Z3205 u118 118)⟩,⟨⟨Z770,Z5029,Z770,Z770⟩,⟨Z1504,Z6258,Z1504,Z1504⟩,⟨Z2406,Z7782,Z2406,Z2406⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,Z5098,Z800,Z800⟩,⟨Z1533,Z6366,Z1533,Z1533⟩,(R u44 Z2441 44)⟩,⟨⟨Z287,Z3745,Z287,Z287⟩,⟨(R u91 Z977 91),Z5432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,Z6798,Z1658,Z1658⟩,(R u116 Z2694 116)⟩,⟨⟨(R u27 Z518 27),(R Z4792 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1177 85),(R Z5610 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1995 101),Z7067,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z687,Z4917,Z687,Z687⟩,⟨(R u91 Z1384 91),Z5871,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7476 u54 54) u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3268⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3495,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z817,Z5175,Z817,Z817⟩,⟨Z1551,Z6510,Z1551,Z1551⟩,Z2464⟩,⟨⟨(R Z347 u69 69),Z3837,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 Z1022 116),(R Z5470 u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1811,Z6887,Z1811,Z1811⟩,(R u55 Z2815 55)⟩,⟨⟨(R u10 Z566 10),(R Z4818 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1222 u8 8),(R Z5709 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2056,(R (R Z7160 u54 54) u118 118),Z2056,Z2056⟩,Z3105⟩,⟨⟨(R Z719 u74 74),Z4954,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1403 27),Z6042,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z7543 u54 54) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5316,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),(R (R Z6662 u54 54) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2519 121)⟩,⟨⟨Z391,Z3886,Z391,Z391⟩,⟨(R u85 Z1073 85),Z5513,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1879 37),Z6938,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u116 Z2903 116)⟩,⟨⟨(R Z616 u108 108),(R Z4858 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1252,Z5751,Z1252,Z1252⟩,⟨Z2117,(R (R Z7350 u54 54) u118 118),Z2117,Z2117⟩,Z3177⟩,⟨⟨Z751,Z5008,Z751,Z751⟩,⟨Z1477,Z6114,Z1477,Z1477⟩,⟨Z2377,(R (R Z7679 u54 54) u118 118),Z2377,Z2377⟩,Z3314⟩⟩,⟨⟨⟨Z181,Z3647,Z181,Z181⟩,⟨Z927,Z5372,Z927,Z927⟩,⟨Z1640,Z6733,Z1640,Z1640⟩,(R u116 Z2674 116)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4743 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1123 85),Z5569,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z6989 u54 54) u118 118),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z671,(R Z4899 u8 8),Z671,Z671⟩,⟨Z1348,Z5789,Z1348,Z1348⟩,⟨Z2214,(R (R Z7408 u54 54) u118 118),Z2214,Z2214⟩,(R Z3210 u118 118)⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨Z1508,Z6276,Z1508,Z1508⟩,⟨Z2415,Z7803,Z2415,Z2415⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,Z5051,Z780,Z780⟩,⟨Z1513,Z6306,Z1513,Z1513⟩,⟨Z2430,Z7836,Z2430,Z2430⟩⟩,⟨⟨Z191,Z3689,Z191,Z191⟩,⟨Z933,(R Z5380 u36 36),Z933,Z933⟩,⟨Z1646,Z6773,Z1646,Z1646⟩,(R u116 Z2682 116)⟩,⟨⟨(R Z455 u74 74),(R Z4753 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1132,Z5584,Z1132,Z1132⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7010,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z676 10),Z4904,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1357 u74 74),Z5821,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2222,Z7429,Z2222,Z2222⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z805,(R Z5117 u36 36),Z805,Z805⟩,⟨Z1540,(R (R Z6390 u54 54) u118 118),Z1540,Z1540⟩,(R u44 Z2446 44)⟩,⟨⟨(R Z298 u69 69),Z3754,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z990,Z5441,Z990,Z990⟩,⟨(R u98 Z1758 98),(R (R Z6826 u54 54) u118 118),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u116 Z2699 116)⟩,⟨⟨(R u91 Z541 91),(R (R Z4803 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1199 u119 119),Z5630,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7079 u54 54) u118 118),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z699,Z4930,Z699,Z699⟩,⟨(R u91 Z1390 91),Z5976,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z7506,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z822,Z5191,Z822,Z822⟩,⟨(R u27 Z1559 27),Z6572,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2475⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1029,Z5481,Z1029,Z1029⟩,⟨(R Z1817 u97 97),Z6900,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u55 Z2827 55)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4826 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1230,(R Z5716 u36 36),Z1230,Z1230⟩,⟨Z2061,Z7308,Z2061,Z2061⟩,(R u121 Z3137 121)⟩,⟨⟨Z726,Z4963,Z726,Z726⟩,⟨(R u91 Z1425 91),Z6078,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R Z7565 u54 54) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z888,Z5337,Z888,Z888⟩,⟨Z1614,(R (R Z6706 u54 54) u118 118),Z1614,Z1614⟩,(R u116 (R u98 Z2570 98) 116)⟩,⟨⟨Z396,Z4095,Z396,Z396⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5529,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6951,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z634,(R (R Z4865 u8 8) u36 36),Z634,Z634⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5765 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2136 10),Z7371,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R Z3184 u54 54)⟩,⟨⟨Z758,(R Z5017 u36 36),Z758,Z758⟩,⟨(R u85 Z1488 85),(R (R Z6158 u54 54) u118 118),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2382,(R (R Z7709 u54 54) u118 118),Z2382,Z2382⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,Z5066,Z787,Z787⟩,⟨Z1517,Z6320,Z1517,Z1517⟩,Z2434⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3694,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z945 27),Z5401,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,Z6782,Z1650,Z1650⟩,(R u116 Z2686 116)⟩,⟨⟨(R u10 Z478 10),(R Z4766 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1147 u118 118),Z5596,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1971 37),(R (R Z7028 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z680,Z4908,Z680,Z680⟩,⟨(R u27 Z1377 27),Z5848,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2229 44),(R (R Z7441 u54 54) u118 118),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3260⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3470,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z810,Z5139,Z810,Z810⟩,⟨Z1544,Z6460,Z1544,Z1544⟩,Z2450⟩,⟨⟨(R Z324 u8 8),Z3818,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1011 u52 52),Z5460,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6853 u54 54) u118 118),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u91 Z550 91),(R Z4810 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,Z5648,Z1206,Z1206⟩,⟨Z2042,Z7110,Z2042,Z2042⟩,Z3052⟩,⟨⟨Z706,(R Z4942 u36 36),Z706,Z706⟩,⟨(R u27 Z1395 27),Z6006,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),(R (R Z7519 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z827,(R Z5270 u36 36),Z827,Z827⟩,⟨(R u27 Z1572 27),(R (R Z6617 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2482 u108 108)⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨(R u116 Z1033 116),Z5492,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 Z1850 116),Z6921,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u55 Z2832 55)⟩,⟨⟨(R u44 Z585 44),(R Z4836 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1242,Z5737,Z1242,Z1242⟩,⟨(R u121 Z2093 121),Z7332,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z731,Z4980,Z731,Z731⟩,⟨(R u91 Z1429 91),(R (R Z6090 u54 54) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,Z7655,Z2356,Z2356⟩,Z3303⟩⟩,⟨⟨⟨Z149,Z3614,Z149,Z149⟩,⟨Z904,Z5350,Z904,Z904⟩,⟨Z1626,Z6717,Z1626,Z1626⟩,(R u116 (R u98 Z2583 98) 116)⟩,⟨⟨Z400,(R Z4736 u8 8),Z400,Z400⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5540,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6973,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z648,(R Z4879 u8 8),Z648,Z648⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5772 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z7387,Z2170,Z2170⟩,Z3196⟩,⟨⟨Z764,Z5021,Z764,Z764⟩,⟨Z1501,Z6234,Z1501,Z1501⟩,⟨Z2401,Z7770,Z2401,Z2401⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z5090,Z796,Z796⟩,⟨Z1526,(R (R Z6338 u54 54) u118 118),Z1526,Z1526⟩,Z2438⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3729,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5417,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,Z6792,Z1654,Z1654⟩,(R u116 Z2690 116)⟩,⟨⟨(R u10 Z483 10),(R Z4786 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u55 Z1168 55),Z5606,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1985 101),Z7056,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z684 10),Z4912,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1381 91),Z5852,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2236 44),Z7463,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3265⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3489,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z814,Z5168,Z814,Z814⟩,⟨Z1548,Z6476,Z1548,Z1548⟩,(R u44 Z2454 44)⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1018,(R Z5465 u36 36),Z1018,Z1018⟩,⟨(R Z1787 u36 36),(R (R Z6871 u54 54) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u55 Z2810 55)⟩,⟨⟨(R u91 Z558 91),(R Z4814 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1214,Z5662,Z1214,Z1214⟩,⟨Z2053,Z7146,Z2053,Z2053⟩,(R u116 Z3089 116)⟩,⟨⟨Z713,Z4950,Z713,Z713⟩,⟨(R u27 Z1400 27),Z6030,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z7538,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u65 Z859 65),Z5287,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z6628,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2486 u108 108)⟩,⟨⟨Z388,Z3876,Z388,Z388⟩,⟨(R u85 Z1069 85),Z5508,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u98 Z1857 98),Z6934,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u55 Z2869 55)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4852 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1249,Z5748,Z1249,Z1249⟩,⟨(R u121 Z2106 121),(R (R Z7340 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158⟩,⟨⟨Z738,(R Z4992 u36 36),Z738,Z738⟩,⟨(R Z1469 u21 21),Z6106,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,(R (R Z7664 u54 54) u118 118),Z2368,Z2368⟩,Z3311⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3642,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z909,Z5368,Z909,Z909⟩,⟨Z1631,(R (R Z6728 u54 54) u118 118),Z1631,Z1631⟩,(R u116 Z2623 116)⟩,⟨⟨Z404,(R Z4740 u8 8),Z404,Z404⟩,⟨Z1109,(R Z5550 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1933 101),(R (R Z6979 u54 54) u118 118),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),(R Z4887 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1324 10),(R Z5785 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2207,Z7400,Z2207,Z2207⟩,(R Z3206 u118 118)⟩,⟨⟨Z771,Z5032,Z771,Z771⟩,⟨Z1505,Z6260,Z1505,Z1505⟩,⟨Z2407,(R (R Z7784 u54 54) u118 118),Z2407,Z2407⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z801 u8 8),Z5100,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1534,Z6370,Z1534,Z1534⟩,(R u44 Z2442 44)⟩,⟨⟨Z290,Z3746,Z290,Z290⟩,⟨(R u91 Z979 91),(R Z5433 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6800,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2695 116)⟩,⟨⟨(R u27 Z522 27),(R Z4799 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1180,(R Z5616 u36 36),Z1180,Z1180⟩,⟨(R u101 Z1997 101),Z7068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z688 10),Z4918,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1385 91),Z5872,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2246 44),(R (R Z7480 u54 54) u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z818,Z5176,Z818,Z818⟩,⟨Z1552,(R (R Z6521 u54 54) u118 118),Z1552,Z1552⟩,Z2465⟩,⟨⟨(R Z348 u69 69),Z3841,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u116 Z1025 116),(R Z5472 u36 36),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1812 u97 97),Z6889,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u55 Z2817 55)⟩,⟨⟨(R u44 Z572 44),(R Z4819 u8 8),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1224 u8 8),(R Z5710 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2057,(R (R Z7164 u54 54) u118 118),Z2057,Z2057⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z720 u74 74),Z4955,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1421 91),Z6056,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,Z7552,Z2325,Z2325⟩,Z3289⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5317 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z6663 u54 54) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2523 121)⟩,⟨⟨Z392,Z3888,Z392,Z392⟩,⟨(R u85 Z1075 85),Z5517,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1880 37),Z6940,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u116 Z2904 116)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4859 u8 8) u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1253,Z5752,Z1253,Z1253⟩,⟨(R u44 Z2118 44),Z7362,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R Z3180 u54 54)⟩,⟨⟨Z752,Z5010,Z752,Z752⟩,⟨(R u85 Z1481 85),Z6126,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,(R (R Z7686 u54 54) u118 118),Z2378,Z2378⟩,Z3315⟩⟩,⟨⟨⟨Z184,Z3651,Z184,Z184⟩,⟨Z929,(R Z5374 u36 36),Z929,Z929⟩,⟨Z1641,Z6734,Z1641,Z1641⟩,(R u116 Z2675 116)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4744 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1124 85),Z5570,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1940 101),Z7001,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z672 10),(R Z4900 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1351,Z5793,Z1351,Z1351⟩,⟨(R Z2217 u108 108),Z7410,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3211⟩,⟨⟨Z775,Z5038,Z775,Z775⟩,⟨Z1509,(R (R Z6282 u54 54) u118 118),Z1509,Z1509⟩,⟨Z2417,(R (R Z7805 u54 54) u118 118),Z2417,Z2417⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,Z5056,Z781,Z781⟩,⟨Z1514,Z6308,Z1514,Z1514⟩,⟨Z2431,(R (R Z7841 u54 54) u118 118),Z2431,Z2431⟩⟩,⟨⟨Z192,Z3690,Z192,Z192⟩,⟨Z934,(R Z5381 u36 36),Z934,Z934⟩,⟨Z1647,(R (R Z6776 u54 54) u118 118),Z1647,Z1647⟩,(R u116 Z2683 116)⟩,⟨⟨(R u10 Z460 10),(R Z4755 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1133,Z5587,Z1133,Z1133⟩,⟨(R u37 Z1962 37),Z7011,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z677 10),Z4905,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1358 u74 74),Z5822,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2224 44),(R (R Z7431 u54 54) u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3247⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3460,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z806,Z5120,Z806,Z806⟩,⟨Z1541,(R (R Z6391 u54 54) u118 118),Z1541,Z1541⟩,(R u44 Z2447 44)⟩,⟨⟨Z300,Z3755,Z300,Z300⟩,⟨Z992,Z5443,Z992,Z992⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6833,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2700⟩,⟨⟨(R u91 Z544 91),(R Z4805 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z5631,Z1201,Z1201⟩,⟨(R (R Z2035 u8 8) u38 38),Z7089,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z700,Z4939,Z700,Z700⟩,⟨(R u91 Z1391 91),Z5986,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z7507,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z823,Z5192,Z823,Z823⟩,⟨(R u27 Z1565 27),Z6582,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2476⟩,⟨⟨Z381,Z3862,Z381,Z381⟩,⟨(R u116 Z1030 116),Z5484,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 Z1845 98),Z6917,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u55 Z2829 55)⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R Z4827 u8 8),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1235,Z5734,Z1235,Z1235⟩,⟨Z2062,Z7312,Z2062,Z2062⟩,(R u121 Z3138 121)⟩,⟨⟨Z727,Z4964,Z727,Z727⟩,⟨(R u91 Z1426 91),Z6082,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z7640 u54 54) u118 118),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3599,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,Z5338,Z894,Z894⟩,⟨Z1620,(R (R Z6708 u54 54) u118 118),Z1620,Z1620⟩,(R u98 Z2577 98)⟩,⟨⟨Z397,(R Z4733 u8 8),Z397,Z397⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5530,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6954,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z640,(R (R Z4866 u8 8) u36 36),Z640,Z640⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5767 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u98 Z2148 98),Z7372,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3187⟩,⟨⟨Z759,(R Z5018 u36 36),Z759,Z759⟩,⟨(R u85 Z1493 85),(R (R Z6159 u54 54) u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2388,(R (R Z7720 u54 54) u118 118),Z2388,Z2388⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z789,Z5072,Z789,Z789⟩,⟨Z1518,Z6326,Z1518,Z1518⟩,Z2435⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3696,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),Z5402,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,Z6784,Z1651,Z1651⟩,(R u116 Z2687 116)⟩,⟨⟨(R u10 Z480 10),(R Z4767 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1148,Z5600,Z1148,Z1148⟩,⟨(R u55 (R u37 Z1972 37) 55),Z7030,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2975 121)⟩,⟨⟨Z681,Z4909,Z681,Z681⟩,⟨(R u91 Z1378 91),Z5849,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2230 44),Z7453,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z5141,Z811,Z811⟩,⟨Z1545,Z6461,Z1545,Z1545⟩,Z2451⟩,⟨⟨Z326,Z3822,Z326,Z326⟩,⟨(R Z1012 u52 52),Z5461,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6857,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u91 Z554 91),(R Z4811 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1208,Z5656,Z1208,Z1208⟩,⟨Z2045,(R (R Z7115 u54 54) u118 118),Z2045,Z2045⟩,(R u44 Z3064 44)⟩,⟨⟨Z707,Z4944,Z707,Z707⟩,⟨(R u27 Z1396 27),(R (R Z6018 u54 54) u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z7531,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z828,(R Z5274 u36 36),Z828,Z828⟩,⟨(R u91 Z1580 91),(R (R Z6618 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2483 u108 108)⟩,⟨⟨Z385,Z3873,Z385,Z385⟩,⟨(R u116 Z1034 116),Z5504,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1851,Z6924,Z1851,Z1851⟩,Z2859⟩,⟨⟨Z596,(R Z4838 u8 8),Z596,Z596⟩,⟨Z1243,Z5745,Z1243,Z1243⟩,⟨(R u121 Z2096 121),Z7334,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z732,(R Z4981 u36 36),Z732,Z732⟩,⟨(R u91 Z1430 91),(R (R Z6091 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,(R (R Z7657 u54 54) u118 118),Z2362,Z2362⟩,Z3305⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3616,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z905,Z5352,Z905,Z905⟩,⟨Z1628,Z6722,Z1628,Z1628⟩,(R u98 Z2587 98)⟩,⟨⟨Z401,(R Z4737 u8 8),Z401,Z401⟩,⟨Z1095,(R Z5543 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z6974,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z656,(R Z4882 u8 8),Z656,Z656⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5773 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2172 44),(R (R Z7389 u54 54) u118 118),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3200⟩,⟨⟨Z765,Z5022,Z765,Z765⟩,⟨Z1502,Z6238,Z1502,Z1502⟩,⟨Z2403,Z7771,Z2403,Z2403⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z5091,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1531,(R (R Z6340 u54 54) u118 118),Z1531,Z1531⟩,Z2439⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3742,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z5420,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z6794,Z1656,Z1656⟩,(R u116 Z2691 116)⟩,⟨⟨(R u10 Z484 10),(R Z4788 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1175 85),Z5607,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1986 101),Z7057,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z685,Z4913,Z685,Z685⟩,⟨(R u91 Z1382 91),Z5869,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2239 44),(R (R Z7465 u54 54) u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,Z5171,Z815,Z815⟩,⟨Z1549,(R (R Z6482 u54 54) u118 118),Z1549,Z1549⟩,Z2455⟩,⟨⟨Z343,Z3833,Z343,Z343⟩,⟨(R u116 Z1019 116),(R Z5466 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1788 u36 36),(R (R Z6875 u54 54) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u55 Z2811 55)⟩,⟨⟨Z560,(R Z4815 u8 8),Z560,Z560⟩,⟨Z1216,(R Z5671 u36 36),Z1216,Z1216⟩,⟨Z2054,Z7147,Z2054,Z2054⟩,(R u116 Z3096 116)⟩,⟨⟨Z717,Z4951,Z717,Z717⟩,⟨(R u27 Z1401 27),Z6038,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z7540,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5288,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),Z6654,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2487 u108 108)⟩,⟨⟨Z389,Z3879,Z389,Z389⟩,⟨(R u85 Z1070 85),Z5509,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6935,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2879⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4856 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1250,Z5749,Z1250,Z1250⟩,⟨(R u121 Z2109 121),Z7344,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3168⟩,⟨⟨Z739,Z4995,Z739,Z739⟩,⟨(R u85 Z1475 85),Z6108,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2374,Z7673,Z2374,Z2374⟩,Z3312⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3644,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z918,Z5370,Z918,Z918⟩,⟨Z1632,Z6730,Z1632,Z1632⟩,(R u116 Z2630 116)⟩,⟨⟨Z405,(R (R Z4741 u8 8) u36 36),Z405,Z405⟩,⟨Z1112,Z5559,Z1112,Z1112⟩,⟨(R u101 Z1935 101),Z6983,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),(R Z4888 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1329,(R Z5787 u36 36),Z1329,Z1329⟩,⟨Z2209,Z7403,Z2209,Z2209⟩,(R Z3208 u118 118)⟩,⟨⟨Z772,Z5033,Z772,Z772⟩,⟨Z1506,Z6270,Z1506,Z1506⟩,⟨Z2409,(R (R Z7788 u54 54) u118 118),Z2409,Z2409⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z802 u8 8),Z5104,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1535,Z6372,Z1535,Z1535⟩,Z2443⟩,⟨⟨(R Z295 u69 69),Z3749,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z980 91),Z5435,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1752 98),Z6801,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u116 Z2696 116)⟩,⟨⟨(R u27 Z528 27),(R Z4800 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1182,Z5625,Z1182,Z1182⟩,⟨(R u101 Z1999 101),Z7071,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z689 10),Z4919,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1387 91),Z5954,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7482,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3270⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3510,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z819,Z5177,Z819,Z819⟩,⟨Z1553,(R (R Z6522 u54 54) u118 118),Z1553,Z1553⟩,Z2469⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1026,Z5473,Z1026,Z1026⟩,⟨(R Z1813 u97 97),Z6892,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u55 Z2819 55)⟩,⟨⟨(R u44 Z574 44),(R Z4821 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1225 u8 8),(R Z5712 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2058,(R (R Z7171 u54 54) u118 118),Z2058,Z2058⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z722 u74 74),Z4957,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1422 91),Z6066,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R (R Z7554 u54 54) u118 118),Z2329,Z2329⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,Z5323,Z883,Z883⟩,⟨(R u91 Z1597 91),(R (R Z6664 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2525 121)⟩,⟨⟨Z393,Z3891,Z393,Z393⟩,⟨(R u85 Z1077 85),Z5518,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1881 37),Z6941,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2905⟩,⟨⟨Z618,(R (R Z4860 u8 8) u36 36),Z618,Z618⟩,⟨Z1254,(R Z5760 u36 36),Z1254,Z1254⟩,⟨(R u10 Z2124 10),Z7365,(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3181⟩,⟨⟨Z753,Z5011,Z753,Z753⟩,⟨(R u85 Z1482 85),Z6146,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2379,Z7697,Z2379,Z2379⟩,Z3316⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z930,(R Z5376 u36 36),Z930,Z930⟩,⟨Z1642,(R (R Z6745 u54 54) u118 118),Z1642,Z1642⟩,(R u116 Z2677 116)⟩,⟨⟨(R u65 Z443 65),(R Z4747 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1126 85),Z5571,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,Z7004,Z1958,Z1958⟩,(R u121 Z2945 121)⟩,⟨⟨Z673,(R Z4901 u8 8),Z673,Z673⟩,⟨(R Z1354 u74 74),Z5799,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2219 u108 108),Z7425,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u55 Z3219 55)⟩,⟨⟨Z776,Z5039,Z776,Z776⟩,⟨Z1510,(R (R Z6284 u54 54) u118 118),Z1510,Z1510⟩,⟨Z2421,(R (R Z7809 u54 54) u118 118),Z2421,Z2421⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,Z5062,Z783,Z783⟩,⟨Z1515,Z6314,Z1515,Z1515⟩,⟨Z2432,(R (R Z7847 u54 54) u118 118),Z2432,Z2432⟩⟩,⟨⟨Z193,Z3691,Z193,Z193⟩,⟨Z935,Z5390,Z935,Z935⟩,⟨Z1648,Z6779,Z1648,Z1648⟩,(R u116 Z2684 116)⟩,⟨⟨(R u10 Z472 10),(R Z4760 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1135,Z5591,Z1135,Z1135⟩,⟨(R u37 Z1969 37),(R (R Z7013 u54 54) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z678 10),Z4906,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1363 27),Z5834,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2226 44),Z7435,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨Z35,Z3463,Z35,Z35⟩,⟨Z807,Z5123,Z807,Z807⟩,⟨Z1542,(R (R Z6392 u54 54) u118 118),Z1542,Z1542⟩,(R u44 Z2448 44)⟩,⟨⟨(R Z322 u8 8),Z3756,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1001,Z5452,Z1001,Z1001⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z6836 u54 54) u118 118),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u55 (R u37 Z2712 37) 55)⟩,⟨⟨(R u91 Z546 91),(R Z4806 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,Z5634,Z1202,Z1202⟩,⟨(R (R Z2036 u8 8) u36 36),Z7090,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z701,Z4940,Z701,Z701⟩,⟨(R u91 Z1392 91),Z5994,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R (R Z7509 u54 54) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z825,Z5261,Z825,Z825⟩,⟨(R u27 Z1566 27),(R (R Z6590 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2477⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨(R u116 Z1031 116),Z5485,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6918,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u55 Z2830 55)⟩,⟨⟨(R u44 Z583 44),(R (R Z4828 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1237,Z5735,Z1237,Z1237⟩,⟨Z2063,Z7314,Z2063,Z2063⟩,(R u121 Z3142 121)⟩,⟨⟨Z728,(R Z4969 u36 36),Z728,Z728⟩,⟨(R u91 Z1427 91),Z6084,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),Z7652,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3299⟩⟩,⟨⟨⟨Z139,Z3603,Z139,Z139⟩,⟨Z897,Z5340,Z897,Z897⟩,⟨Z1621,Z6713,Z1621,Z1621⟩,(R u116 (R u98 Z2581 98) 116)⟩,⟨⟨Z398,(R Z4734 u8 8),Z398,Z398⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5532 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R Z6956 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z643,(R (R Z4867 u8 8) u36 36),Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5770 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u98 Z2160 98),(R (R Z7374 u54 54) u118 118),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3188⟩,⟨⟨Z760,(R Z5019 u36 36),Z760,Z760⟩,⟨Z1496,(R (R Z6160 u54 54) u118 118),Z1496,Z1496⟩,⟨Z2389,(R (R Z7724 u54 54) u118 118),Z2389,Z2389⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z790,Z5077,Z790,Z790⟩,⟨Z1519,Z6330,Z1519,Z1519⟩,(R u44 Z2436 44)⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨(R u91 Z964 91),Z5414,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,Z6788,Z1652,Z1652⟩,(R u116 Z2688 116)⟩,⟨⟨(R u10 Z481 10),(R Z4777 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u55 Z1158 55),Z5601,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u37 Z1973 37),(R (R Z7035 u54 54) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z682 10),Z4910,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1379 91),Z5850,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2233 44),(R (R Z7458 u54 54) u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3472,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z812,(R Z5156 u36 36),Z812,Z812⟩,⟨Z1546,Z6463,Z1546,Z1546⟩,(R u44 Z2452 44)⟩,⟨⟨Z331,Z3823,Z331,Z331⟩,⟨(R Z1013 u52 52),Z5462,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1765,Z6858,Z1765,Z1765⟩,(R u55 Z2807 55)⟩,⟨⟨(R u91 Z555 91),(R Z4812 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1210,Z5660,Z1210,Z1210⟩,⟨Z2046,(R (R Z7125 u54 54) u118 118),Z2046,Z2046⟩,(R u44 Z3071 44)⟩,⟨⟨Z711,Z4945,Z711,Z711⟩,⟨(R u27 Z1398 27),(R (R Z6020 u54 54) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z7533,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z829,(R Z5276 u36 36),Z829,Z829⟩,⟨(R u91 Z1584 91),(R (R Z6619 u54 54) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2484 u108 108)⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨(R u116 Z1035 116),Z5506,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1854 116),Z6926,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u55 Z2867 55)⟩,⟨⟨Z608,(R Z4847 u8 8),Z608,Z608⟩,⟨Z1244,Z5746,Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z7335,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z733,Z4983,Z733,Z733⟩,⟨Z1446,(R (R Z6092 u54 54) u118 118),Z1446,Z1446⟩,⟨Z2365,Z7661,Z2365,Z2365⟩,Z3308⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3619,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z906,Z5361,Z906,Z906⟩,⟨Z1629,Z6723,Z1629,Z1629⟩,Z2594⟩,⟨⟨Z402,(R Z4738 u8 8),Z402,Z402⟩,⟨Z1106,(R Z5544 u36 36),Z1106,Z1106⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6976,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z665 u69 69),(R Z4885 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,(R Z5778 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2175 44),Z7391,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3203⟩,⟨⟨Z768,Z5026,Z768,Z768⟩,⟨Z1503,Z6252,Z1503,Z1503⟩,⟨Z2404,(R (R Z7773 u54 54) u118 118),Z2404,Z2404⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z799 u8 8),(R Z5092 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1532,Z6358,Z1532,Z1532⟩,(R u44 Z2440 44)⟩,⟨⟨(R Z272 u38 38),Z3743,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z973 91),Z5431,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z6795,Z1657,Z1657⟩,(R u116 Z2692 116)⟩,⟨⟨(R u10 Z485 10),(R (R Z4789 u8 8) u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1176 85),(R Z5609 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1988 101),(R (R Z7065 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z686,Z4914,Z686,Z686⟩,⟨(R u91 Z1383 91),Z5870,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2242 44),Z7474,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z816,Z5174,Z816,Z816⟩,⟨Z1550,(R (R Z6484 u54 54) u118 118),Z1550,Z1550⟩,Z2463⟩,⟨⟨Z346,Z3835,Z346,Z346⟩,⟨Z1021,(R Z5469 u36 36),Z1021,Z1021⟩,⟨Z1800,(R (R Z6882 u54 54) u118 118),Z1800,Z1800⟩,(R u55 Z2813 55)⟩,⟨⟨Z565,(R (R Z4816 u8 8) u36 36),Z565,Z565⟩,⟨Z1219,Z5691,Z1219,Z1219⟩,⟨Z2055,(R (R Z7149 u54 54) u118 118),Z2055,Z2055⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z718 u74 74),Z4953,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1402 27),Z6040,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z7541,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u65 Z866 65),Z5291,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R (R Z6661 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2516 121)⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨(R u85 Z1072 85),Z5510,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u116 Z1863 116),Z6937,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2902 116)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4857 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1251,Z5750,Z1251,Z1251⟩,⟨(R Z2112 u97 97),Z7347,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3174⟩,⟨⟨Z747,Z5005,Z747,Z747⟩,⟨Z1476,Z6110,Z1476,Z1476⟩,⟨Z2376,(R (R Z7675 u54 54) u118 118),Z2376,Z2376⟩,Z3313⟩⟩,⟨⟨⟨Z175,Z3645,Z175,Z175⟩,⟨Z920,Z5371,Z920,Z920⟩,⟨Z1634,Z6732,Z1634,Z1634⟩,(R Z2646 u119 119)⟩,⟨⟨Z406,(R Z4742 u8 8),Z406,Z406⟩,⟨(R u85 Z1122 85),Z5568,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6986,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),(R Z4898 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1344,(R Z5788 u36 36),Z1344,Z1344⟩,⟨Z2211,Z7405,Z2211,Z2211⟩,(R Z3209 u118 118)⟩,⟨⟨Z773,Z5035,Z773,Z773⟩,⟨Z1507,Z6274,Z1507,Z1507⟩,⟨Z2412,(R (R Z7795 u54 54) u118 118),Z2412,Z2412⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z803 u8 8),Z5115,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1536,Z6382,Z1536,Z1536⟩,Z2444⟩,⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z982 91),Z5436,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1753 98),(R (R Z6803 u54 54) u118 118),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u116 Z2697 116)⟩,⟨⟨(R u27 Z531 27),(R Z4801 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),Z5627,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2011,Z7073,Z2011,Z2011⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z690 10),Z4920,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1388 91),Z5966,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z7487 u54 54) u118 118),Z2276,Z2276⟩,Z3271⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3512,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z820,Z5189,Z820,Z820⟩,⟨(R u27 Z1554 27),(R (R Z6523 u54 54) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2470⟩,⟨⟨(R Z350 u69 69),Z3858,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1027,Z5474,Z1027,Z1027⟩,⟨(R Z1814 u97 97),Z6896,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u55 Z2821 55)⟩,⟨⟨(R u10 Z576 10),(R Z4823 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1226 u8 8),(R Z5713 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2059,Z7301,Z2059,Z2059⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z723 u74 74),Z4958,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1423 91),Z6070,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,Z7556,Z2345,Z2345⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z884,Z5327,Z884,Z884⟩,⟨(R u91 Z1598 91),(R (R Z6678 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2537 u97 97)⟩,⟨⟨Z394,(R Z3995 u8 8),Z394,Z394⟩,⟨(R u85 Z1083 85),Z5519,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1885 37),(R (R Z6943 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2909 u118 118) u119 119)⟩,⟨⟨Z619,(R (R Z4861 u8 8) u36 36),Z619,Z619⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5761 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2129 44),(R (R Z7367 u54 54) u118 118),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3182 u54 54)⟩,⟨⟨Z754,(R Z5013 u36 36),Z754,Z754⟩,⟨Z1483,Z6150,Z1483,Z1483⟩,⟨Z2380,Z7699,Z2380,Z2380⟩,Z3317⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,⟨Z931,(R Z5378 u36 36),Z931,Z931⟩,⟨Z1643,Z6765,Z1643,Z1643⟩,(R u116 Z2678 116)⟩,⟨⟨(R u65 Z447 65),(R Z4748 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1127 85),Z5578,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1959 37),(R (R Z7006 u54 54) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z674,(R Z4902 u8 8),Z674,Z674⟩,⟨Z1355,Z5819,Z1355,Z1355⟩,⟨(R Z2220 u108 108),Z7426,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u55 Z3225 55)⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨Z1511,Z6292,Z1511,Z1511⟩,⟨Z2427,(R (R Z7816 u54 54) u118 118),Z2427,Z2427⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29623 ok29623)
