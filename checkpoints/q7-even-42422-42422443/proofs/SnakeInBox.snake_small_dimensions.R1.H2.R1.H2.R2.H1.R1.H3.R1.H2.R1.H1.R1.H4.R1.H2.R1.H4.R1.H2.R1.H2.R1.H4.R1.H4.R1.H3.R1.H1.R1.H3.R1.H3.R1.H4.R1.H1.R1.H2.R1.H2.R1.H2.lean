import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s31253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250300446) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1135030263882940474) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 8781343811501069385742) (lf 1794243) (lf 1794243)) (lf 2056403)) (node (node (lf 270351) (lf 1144021520219095098) (lf 270351) (lf 270351)) (node (lf 91277957943850287122137102) (lf 806234502782550030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718556701) (lf 6493992585651732906004) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768237)) (node (node (lf 85232590957988797898440714) (lf 9297870667660967264284) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 135804450734148) (lf 1515671) (lf 1515671)) (node (lf 130307497681061) (lf 738678304382681120) (lf 130307497681061) (lf 130307497681061)) (lf 3326221)) (node (node (lf 122608365592719) (lf 1135030262003892254) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 8560009903114404757516) (lf 8523341883) (lf 8523341883)) (node (lf 1941613) (lf 1071953475719954480) (lf 1941613) (lf 1941613)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 954870334661230632) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824421) (lf 1135023667752697940) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698586323) (lf 8707601871202370748430) (lf 14698586323) (lf 14698586323)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 139651400097918) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 806241100255068180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9298167940976811344028) (lf 1071938082557165588) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634747966)) (node (node (lf 1946378261) (lf 9297933718055750565916) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 1071978769118249054) (lf 8120639541) (lf 8120639541)) (node (lf 128108608643271) (lf 990879885126303776) (lf 128108608643271) (lf 128108608643271)) (lf 3408169)) (node (node (lf 106113677910169) (lf 9371900844932887904296) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575985) (lf 8560081960708442816524) (lf 8657575985) (lf 8657575985)) (node (lf 1135037413930401964) (lf 8707908134668730171440) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3449251))) (node (node (node (lf 11342651527) (lf 1135014320024813612) (lf 11342651527) (lf 11342651527)) (node (lf 12550791341) (lf 1135032465456332900) (lf 12550791341) (lf 12550791341)) (node (lf 1098999269653364884) (lf 1152999578522910734) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2040055)) (node (node (lf 954848893111279762) (lf 125359359549540) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106114751783085) (lf 135800424005664) (lf 106114751783085) (lf 106114751783085)) (node (lf 9371954918371161194702) (lf 8117288053041151606810) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841401)) (node (node (lf 88521223397517) (lf 9150422815860589019164) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 8190993956846249820172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274537) (lf 9445795903220870905888) (lf 7047274537) (lf 7047274537)) (lf 3350935)) (node (node (lf 15235063971) (lf 9297996777246626889772) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8191345237617185357836) (lf 1597507) (lf 1597507)) (node (lf 1144045712428351662) (lf 1062977062656868420) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 878297595049787416))) (node (node (node (lf 13691617421) (lf 954870335466537012) (lf 13691617421) (lf 13691617421)) (node (lf 7315234829) (lf 135799081828364) (lf 7315234829) (lf 7315234829)) (node (lf 189121772027928) (lf 9445795893325266255886) (lf 189121772027928) (lf 189121772027928)) (lf 8523833451)) (node (node (lf 7895918115861830975622) (lf 1008900884731887640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 1062947929356861476) (lf 3557072917) (lf 3557072917)) (node (lf 15504023779) (lf 8781442897289941483546) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 52229017165839) (lf 1026943870812586012) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140533) (lf 5903651734897633214476) (lf 8389140533) (lf 8389140533)) (node (lf 1117020816129425608) (lf 8560280132286187012132) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195211)) (node (node (lf 125905692565667) (lf 7822257255745224917044) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 5903624714399380570126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 860209) (lf 9445777922907221852254) (lf 860209) (lf 860209)) (lf 878300893853155356)))) (node (node (node (node (lf 286727) (lf 1026927928028200990) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 123158725656640) (lf 15503515811) (lf 15503515811)) (node (lf 15906611405) (lf 720654010268516366) (lf 15906611405) (lf 15906611405)) (lf 1728691)) (node (node (lf 401441) (lf 123158390112320) (lf 401441) (lf 401441)) (node (lf 16040468655) (lf 98415820701710) (lf 16040468655) (lf 16040468655)) (node (lf 12839492372788973043740) (lf 792714902841458708) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719069)) (node (node (lf 102815008776339) (lf 900812294920142876) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466519) (lf 129754385449028) (lf 1466519) (lf 1466519)) (node (lf 134706081079461) (lf 8560027928508030550048) (lf 134706081079461) (lf 134706081079461)) (lf 3375377)) (node (node (lf 8191210140627843104910) (lf 9297969753449839362088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 6493992581253686394892) (lf 12953575611) (lf 12953575611)) (node (lf 8389501029) (lf 8707755012281399296048) (lf 8389501029) (lf 8389501029)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 1035935127954047016) (lf 4630814725) (lf 4630814725)) (node (lf 15637749927) (lf 1117019164847833190) (lf 15637749927) (lf 15637749927)) (node (lf 8043744303020015894674) (lf 7305703364793423233038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114357)) (node (node (lf 83418980840616371656237074) (lf 1026937276360065108) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719401) (lf 1112518860265586708) (lf 3288719401) (lf 3288719401)) (node (lf 1826911) (lf 8707854076080038838292) (lf 1826911) (lf 1826911)) (lf 141304358985951)) (node (node (lf 6241361947) (lf 7822203199355556839452) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 1112519965682810988) (lf 8120639529) (lf 8120639529)) (node (lf 131407143526599) (lf 1071944679626932256) (lf 131407143526599) (lf 131407143526599)) (lf 3359023)) (node (node (lf 123705863938201) (lf 8486529186987256873000) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744817) (lf 990868890010025996) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960551) (lf 9445795912016963928112) (lf 7449960551) (lf 7449960551)) (lf 3219847))) (node (node (node (lf 13423018118) (lf 109964250431534) (lf 13423018118) (lf 13423018118)) (node (lf 102266259734690) (lf 9150621013826612281444) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376054855) (lf 8191345238716696985614) (lf 6376054855) (lf 6376054855)) (lf 2039929)) (node (node (lf 2080579607) (lf 139653010710654) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 1044933530578911264) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371954918370892693662) (lf 8781370839695903424538) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8658083905)) (node (node (lf 121506572230797) (lf 1026930676673052700) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362559541) (lf 9445372553860781031436) (lf 4362559541) (lf 4362559541)) (node (lf 66527500738601) (lf 8117360116132747804708) (lf 66527500738601) (lf 66527500738601)) (lf 3547567)) (node (node (lf 29140078370853) (lf 954873083708735532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9445723834631716569100) (lf 1728707) (lf 1728707)) (node (lf 7449976881) (lf 1153051255569743940) (lf 7449976881) (lf 7449976881)) (lf 954870333587488792))) (node (node (node (lf 2080497671) (lf 1035935128759353396) (lf 2080497671) (lf 2080497671)) (node (lf 11611185293) (lf 1044933529236733964) (lf 11611185293) (lf 11611185293)) (node (lf 6241869851) (lf 693635711039127572) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 10268893333) (lf 1008922874964770840) (lf 10268893333) (lf 10268893333)) (node (lf 134702322458773) (lf 990890336124108848) (lf 134702322458773) (lf 134702322458773)) (node (lf 15504007331) (lf 1071941381092048922) (lf 15504007331) (lf 15504007331)) (lf 1157564759124410560)) (node (node (lf 88521357615247) (lf 8486529180390187106332) (lf 88521357615247) (lf 88521357615247)) (node (lf 3557138461) (lf 8117261023746805940236) (lf 3557138461) (lf 3557138461)) (node (lf 1925227) (lf 8707863092075386617892) (lf 1925227) (lf 1925227)) (lf 3211609)) (node (node (lf 125906229469349) (lf 8412580087702768582708) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 8117234003248553295886) (lf 15638012103) (lf 15638012103)) (lf 1007715) (lf 954870333855924252)))) (node (node (node (node (lf 1204359) (lf 1144021518340046878) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1144037463540351040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 8560009904213916385294) (lf 14966972615) (lf 14966972615)) (lf 8121131109)) (node (node (lf 10134659219) (lf 1135014321366990912) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 1112511163281424398) (lf 131404458762415) (lf 131404458762415)) (node (lf 139103053766813) (lf 8560081965106489327636) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609606975724)) (node (node (lf 981886983952629915) (lf 8486258964412544385052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 1071965574978715718) (lf 1368215) (lf 1368215)) (node (lf 1099008066820260004) (lf 7305703374689027883040) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162395)) (node (node (lf 2214846493) (lf 9297996775047603634216) (lf 2214846493) (lf 2214846493)) (node (lf 12819325103) (lf 8560027917512914272268) (lf 12819325103) (lf 12819325103)) (node (lf 13429788191944845590572) (lf 8560280138883256778800) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3285391))) (node (node (node (lf 1237127) (lf 878300894926897196) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 1117015867118256212) (lf 12416524453) (lf 12416524453)) (node (lf 6241820693) (lf 8707655914397899292686) (lf 6241820693) (lf 6241820693)) (lf 16443547861)) (node (node (lf 86321931657363) (lf 1135023667417153620) (lf 86321931657363) (lf 86321931657363)) (node (lf 401455) (lf 1112516661644951578) (lf 401455) (lf 401455)) (node (lf 1576329145188302878) (lf 9445732846229017837588) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 140204578824383)) (node (node (lf 2214830093) (lf 8486285986010308657180) (lf 2214830093) (lf 2214830093)) (node (lf 16711622837) (lf 5460875833932270125068) (lf 16711622837) (lf 16711622837)) (node (lf 9076843046387410583718) (lf 8560280130087163756576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413)) (node (node (lf 1008894837821505688) (lf 900815594528817196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 1071933684510654476) (lf 141300197695649) (lf 141300197695649)) (node (lf 8523735087) (lf 1071965570347876420) (lf 8523735087) (lf 8523735087)) (lf 3383707))) (node (node (node (lf 106507) (lf 1026927929101942830) (lf 106507) (lf 106507)) (node (lf 128655344124066) (lf 1112467182681440268) (lf 128655344124066) (lf 128655344124066)) (node (lf 1108007568553951382) (lf 9445723835731228196878) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284712)) (node (node (lf 10671562903) (lf 1144039662764933220) (lf 10671562903) (lf 10671562903)) (node (lf 105564995944616) (lf 1071955128343183392) (lf 105564995944616) (lf 105564995944616)) (node (lf 141302345490593) (lf 8560027925209495666714) (lf 141302345490593) (lf 141302345490593)) (lf 8658034753)) (node (node (lf 121506572181645) (lf 1144024266984898588) (lf 121506572181645) (lf 121506572181645)) (node (lf 3959857197) (lf 6493920523659648335884) (lf 3959857197) (lf 3959857197)) (node (lf 128108608659625) (lf 8781442902787499622436) (lf 128108608659625) (lf 128108608659625)) (lf 3260741)) (node (node (lf 88253503491431971867082756) (lf 1117002670294368300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221259480481796) (lf 9445732841830971326476) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657952817) (lf 8707863122861712195676) (lf 8657952817) (lf 8657952817)) (lf 1035935126880305176))) (node (node (node (lf 113260302033030) (lf 878307492936286266) (lf 113260302033030) (lf 113260302033030)) (node (lf 130304007577765) (lf 1071955127001006092) (lf 130304007577765) (lf 130304007577765)) (node (lf 16846135515) (lf 6051252713483388846100) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 12416393365) (lf 6198817663272125448220) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 1112516663121346608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 59930430971973) (lf 8560280126788628873242) (lf 59930430971973) (lf 59930430971973)) (lf 1157563659344150720)) (node (node (lf 122606352326807) (lf 9150620974244193681436) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126495391772) (lf 8781343810401557757964) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15906726115) (lf 9445777891021384646692) (lf 15906726115) (lf 15906726115)) (lf 3244381)) (node (node (lf 1026919682362613922) (lf 1008922876843819060) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1486246157188874250) (lf 9445399576558056931342) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 2007267) (lf 1116999920441557020)))) (node (node (node (node (lf 1597587) (lf 878304193193394216) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 9372081002112122585152) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972559) (lf 6493992582353198022670) (lf 14966972559) (lf 14966972559)) (lf 8389566549)) (node (node (lf 14161240211) (lf 125357748936804) (lf 14161240211) (lf 14161240211)) (node (lf 12819226767) (lf 1112518859862933518) (lf 12819226767) (lf 12819226767)) (node (lf 139103322218653) (lf 990873288056537108) (lf 139103322218653) (lf 139103322218653)) (lf 1153060609204256988)) (node (node (lf 18143888236565) (lf 6420241642551826022428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 1112519964609069148) (lf 1515577) (lf 1515577)) (node (lf 61029808136231) (lf 8707655924293503942688) (lf 61029808136231) (lf 61029808136231)) (lf 3326235)) (node (node (lf 4362346521) (lf 1035937876733116456) (lf 4362346521) (lf 4362346521)) (node (lf 17114325167) (lf 792710504794947596) (lf 17114325167) (lf 17114325167)) (node (lf 130307497500845) (lf 8560289146082511536176) (lf 130307497500845) (lf 130307497500845)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 123158389948460) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 1026943874704900182) (lf 15637815465) (lf 15637815465)) (node (lf 134705007206549) (lf 999877188910612494) (lf 134705007206549) (lf 134705007206549)) (lf 991351)) (node (node (lf 117108525703317) (lf 1026938375871692886) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477609) (lf 1112479278651703328) (lf 4362477609) (lf 4362477609)) (node (lf 140202699612375) (lf 6051252716781923729434) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099733975230)) (node (node (lf 51129237020685) (lf 7822230220953321111580) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 6493893502061884063756) (lf 12416524441) (lf 12416524441)) (node (lf 7047274597) (lf 8707863089876363362336) (lf 7047274597) (lf 7047274597)) (lf 3424567)) (node (node (lf 1008911880453062808) (lf 1008905284120641580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 8560181039900245147660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1144045712696983758) (lf 1153042459476590660) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 878287699444989976))) (node (node (node (lf 3020136461) (lf 1144021519413788718) (lf 3020136461) (lf 3020136461)) (node (lf 7315267629) (lf 1112477078286237708) (lf 7315267629) (lf 7315267629)) (node (lf 8120885333) (lf 8707908115977032499214) (lf 8120885333) (lf 8120885333)) (lf 1153058410315186360)) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 792723702357032996) (lf 1532083) (lf 1532083)) (node (lf 1153045214564941984) (lf 8117360110635189665818) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969569)) (node (node (lf 990878240020267148) (lf 9150539909450900865052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091373) (lf 8559955859918876213260) (lf 8389091373) (lf 8389091373)) (node (lf 136904835899593) (lf 1062939679261229092) (lf 136904835899593) (lf 136904835899593)) (lf 3211591)) (node (node (lf 95119098552483) (lf 1135030262943416364) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468220762288046086) (lf 8781713105571002810380) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1056877) (lf 9445777921807710224476) (lf 1056877) (lf 1056877)) (lf 878288799225069596))) (node (node (node (lf 2214715405) (lf 1026927929907249210) (lf 2214715405) (lf 2214715405)) (node (lf 1433647) (lf 806225706689396750) (lf 1433647) (lf 1433647)) (node (lf 14967070875) (lf 8117288049742616723476) (lf 14967070875) (lf 14967070875)) (lf 8658067549)) (node (node (lf 32437673631771) (lf 7895918118056491204636) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1112519961656279088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162274341) (lf 8781713113267584204826) (lf 59930162274341) (lf 59930162274341)) (lf 3383707)) (node (node (lf 87421577519247) (lf 7822230222052832739358) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 720652910756888588) (lf 4362592287) (lf 4362592287)) (node (lf 16846282987) (lf 990888681219326000) (lf 16846282987) (lf 16846282987)) (lf 3211615)) (node (node (lf 3154452519) (lf 1135030263480287284) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 693632412504244238) (lf 1925325) (lf 1925325)) (lf 2023651) (lf 878296495940796446))))) (node (node (node (node (node (lf 90117) (lf 954870333990141982) (lf 90117) (lf 90117)) (node (lf 11342766215) (lf 8486529196882861523002) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 9445426598155821203470) (lf 1925315) (lf 1925315)) (lf 2056371)) (node (node (lf 401423) (lf 109964250579008) (lf 401423) (lf 401423)) (node (lf 11879702695) (lf 1112479277443743758) (lf 11879702695) (lf 11879702695)) (node (lf 1567320846287716436) (lf 738671707312914452) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 6420223628153316507676) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 135804584968260) (lf 2023609) (lf 2023609)) (node (lf 134706081112293) (lf 7305649331493499338784) (lf 134706081112293) (lf 134706081112293)) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 7822194198753371848744) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 8707583855704349605900) (lf 4228243487) (lf 4228243487)) (node (lf 7315742821) (lf 1153018270220582960) (lf 7315742821) (lf 7315742821)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 963877533915988008) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 1035953272043389028) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 8781388847497343172622) (lf 14698602707) (lf 14698602707)) (lf 16980582645)) (node (node (lf 46732801187861) (lf 963886881576763476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1112485874916261908) (lf 1450033) (lf 1450033)) (node (lf 9298167940976811278492) (lf 1153002877057794068) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 115457138711704186634616894)) (node (node (lf 51129237069845) (lf 9371720694350722990108) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543145) (lf 1112518865902731368) (lf 4362543145) (lf 4362543145)) (node (lf 131407277777095) (lf 999887084515262496) (lf 131407277777095) (lf 131407277777095)) (lf 3424553)) (node (node (lf 123705863954585) (lf 1008923975550156840) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575969) (lf 8707655913298387664908) (lf 8657575969) (lf 8657575969)) (node (lf 9298226494919463764140) (lf 8781695110963702595632) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473785))) (node (node (node (lf 13490135175) (lf 1144021519279570988) (lf 13490135175) (lf 13490135175)) (node (lf 15772016813) (lf 1135033564967960678) (lf 15772016813) (lf 15772016813)) (node (lf 134155184283796) (lf 8117459183229922230286) (lf 134155184283796) (lf 134155184283796)) (lf 2089207)) (node (node (lf 954862087250813074) (lf 126458871177318) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106114751783081) (lf 1112497970349654048) (lf 106114751783081) (lf 106114751783081)) (node (lf 8265145767599913156766) (lf 8191075029336124031002) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658083965)) (node (node (lf 121506840682651) (lf 9297996768450533867548) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 8559928838321111941132) (lf 12819325083) (lf 12819325083)) (node (lf 66527500754985) (lf 9445804910420125663264) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)) (node (node (lf 1368227) (lf 1008911881190506540) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8560280119092047478796) (lf 565315) (lf 565315)) (node (lf 9372022478413690945710) (lf 1071984262045827140) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 878300893584719896))) (node (node (node (lf 112161730035853) (lf 963877534721294388) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686309) (lf 1112497969007476748) (lf 11879686309) (lf 11879686309)) (node (lf 189124053729304) (lf 9445804900524521013262) (lf 189124053729304) (lf 189124053729304)) (lf 8523833403)) (node (node (lf 1253401) (lf 8412490000317058220056) (lf 1253401) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 1071955128611618852) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15772459235) (lf 9445525683944693301274) (lf 15772459235) (lf 15772459235)) (lf 141304224555201)) (node (node (lf 52228882915351) (lf 1117015863360159772) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362444829) (lf 6493947545257412608012) (lf 4362444829) (lf 4362444829)) (node (lf 1117020816129425576) (lf 8707854084876131860516) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363)) (node (node (lf 125906229436579) (lf 9297996781644673400884) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 6051198666989325418510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1056817) (lf 8781713150650979549278) (lf 1056817) (lf 1056817)) (lf 878304192388087836)))) (node (node (node (node (lf 286739) (lf 1035935127282958366) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 1008922877649125440) (lf 11745419399) (lf 11745419399)) (node (lf 14832738445) (lf 7305631307199385174030) (lf 14832738445) (lf 14832738445)) (lf 9224480056518695862450)) (node (node (lf 1225005489071439884) (lf 1026927930309902400) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 97318524477583) (lf 135799216046094) (lf 97318524477583) (lf 97318524477583)) (node (lf 1567320846287667228) (lf 7305703368091958116372) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 7822176177757792567324) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564839) (lf 135805524607044) (lf 1564839) (lf 1564839)) (node (lf 1099008067021611234) (lf 8707601881097975398432) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3440913)) (node (node (lf 8191210140627843072142) (lf 1008908582387138600) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 738667309266403340) (lf 12953575599) (lf 12953575599)) (node (lf 7315693613) (lf 8781541988576371720240) (lf 7315693613) (lf 7315693613)) (lf 3424615))) (node (node (node (lf 1105927) (lf 1116999921246863400) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 1008923978502946900) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 8117360104038119899150) (lf 1744981) (lf 1744981)) (lf 16980549861)) (node (node (lf 83418980840614172431630340) (lf 1035944475614822484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719401) (lf 1071955127537877012) (lf 3288719401) (lf 3288719401)) (node (lf 69825364418591) (lf 8781641052375011262484) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647)) (node (node (lf 18143888187405) (lf 7895990175650529263644) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1153051258992459884) (lf 12953526453) (lf 12953526453)) (node (lf 131407143297191) (lf 1153009474127560736) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)) (node (node (lf 123708011454621) (lf 9150611973642008690728) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 999876089398984716) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523735147) (lf 9445804919216218685488) (lf 8523735147) (lf 8523735147)) (lf 3391869))) (node (node (node (lf 13423149190) (lf 954870335063883822) (lf 13423149190) (lf 13423149190)) (node (lf 128654538801314) (lf 9298276031209849946212) (lf 128654538801314) (lf 128654538801314)) (node (lf 122609976631495) (lf 8560280120191559106574) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955258445950943288)) (node (node (lf 5838675991) (lf 1035953271707844708) (lf 5838675991) (lf 5838675991)) (node (lf 97318457409704) (lf 1112516662047604768) (lf 97318457409704) (lf 97318457409704)) (node (lf 9371950412022486253726) (lf 6493992588950267789338) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8658067577)) (node (node (lf 88521223348365) (lf 1035937875927810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362559533) (lf 5682263784414951669772) (lf 4362559533) (lf 4362559533)) (node (lf 8121032745) (lf 8191147092427720228900) (lf 8121032745) (lf 8121032745)) (lf 3178821)) (node (node (lf 55528357437477) (lf 123158725492780) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 8560289126291302236172) (lf 1859779) (lf 1859779)) (node (lf 8657952873) (lf 1153052355081388100) (lf 8657952873) (lf 8657952873)) (lf 963877532842246168))) (node (node (node (lf 3154370575) (lf 1116999922052169780) (lf 3154370575) (lf 3154370575)) (node (lf 15906218149) (lf 1112516660705427468) (lf 15906218149) (lf 15906218149)) (node (lf 6376087579) (lf 8117261028144852451348) (lf 6376087579) (lf 6376087579)) (lf 16980598971)) (node (node (lf 10805780631) (lf 1008923974476415000) (lf 10805780631) (lf 10805780631)) (node (lf 828761849185206420) (lf 1112510066051481648) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8634112179769926238370) (lf 1153006175592677402) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482770506747171569856)) (node (node (lf 105014166282395) (lf 9150611967044938924060) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389042221) (lf 8191048000041778364428) (lf 8389042221) (lf 8389042221)) (node (lf 7449976939) (lf 8781650068370359042084) (lf 7449976939) (lf 7449976939)) (lf 3277145)) (node (node (lf 125906229502117) (lf 9298023803242437673012) (lf 125906229502117) (lf 125906229502117)) (node (lf 15570903238) (lf 8559955861018387841038) (lf 15570903238) (lf 15570903238)) (lf 111830139851395718072385586) (lf 963877533110681628)))) (node (node (node (node (lf 1335431) (lf 878296496611885096) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 9298185939426093072448) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 8707583856803861233678) (lf 16040714439) (lf 16040714439)) (lf 8121131093)) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 1044933529370951694) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709890928845) (lf 8707655917696434176020) (lf 123709890928845) (lf 123709890928845)) (lf 1153060609606975708)) (node (node (lf 981886983818403986) (lf 9150341751067296202780) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 1112516666074136668) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611172) (lf 8117360113933724549152) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195163)) (node (node (lf 4362346527) (lf 7822284270745919422504) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 8707601870102859120652) (lf 12819325087) (lf 12819325087)) (node (lf 139104127639725) (lf 8707854091473201627184) (lf 139104127639725) (lf 139104127639725)) (lf 3457393))) (node (node (node (lf 1368199) (lf 878304193461829676) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 1135030265627770964) (lf 15637749925) (lf 15637749925)) (node (lf 5704818709) (lf 8781442890692871716878) (lf 5704818709) (lf 5704818709)) (lf 16443547829)) (node (node (lf 99516071190675) (lf 1144030866671910996) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 1112518860668239898) (lf 35737416605737) (lf 35737416605737)) (node (lf 140202833862871) (lf 9445777882225291624468) (lf 140202833862871) (lf 140202833862871)) (lf 140203773386943)) (node (node (lf 51129505521677) (lf 9150368772665060474908) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 5682236762817187397644) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266164902) (lf 8707854082677108604960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797)) (node (node (lf 8265006124671624773784) (lf 1008901985585709100) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 1152998479011282956) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438291503) (lf 1153030364848504900) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))) (node (node (node (lf 122891) (lf 1035935128356700206) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 806229005090111500) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 8560289127390813863950) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445854497302812360888)) (node (node (lf 10268893319) (lf 1117019164512288870) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 1112519960582537248) (lf 434227) (lf 434227)) (node (lf 141302345474209) (lf 8707601877799440515098) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002361)) (node (node (lf 720662262378037388) (lf 7896161312436369653788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959857181) (lf 666609715228344332) (lf 3959857181) (lf 3959857181)) (node (lf 136904835915977) (lf 9445525689442251440164) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 1144024268058640428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565910645915652) (lf 8707908114877520871436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 909361) (lf 8781650099156684619868) (lf 909361) (lf 909361)) (lf 1116999920173121560))) (node (node (node (lf 113261375774854) (lf 109964250529850) (lf 113261375774854) (lf 113261375774854)) (node (lf 130304007577741) (lf 1112519959240359948) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853147) (lf 6493974571253223391252) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 12416458905) (lf 6420178592157042720796) (lf 12416458905) (lf 12416458905)) (node (lf 1098977826827436180) (lf 1062947930162167856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 59930430971941) (lf 8707854079378573721626) (lf 59930430971941) (lf 59930430971941)) (lf 3162371)) (node (node (lf 105014166282383) (lf 9298275991627431346204) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9445426597056309575692) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 8781713118765142343716) (lf 16846266603) (lf 16846266603)) (lf 3277149)) (node (node (lf 1026919682631049378) (lf 8412670159695316156468) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1695949) (lf 5903651735997144842254) (lf 1695949) (lf 1695949)) (lf 2007251) (lf 1135014318951071772)))) (node (node (node (node (lf 1597603) (lf 878307491728326696) (lf 1597603) (lf 1597603)) (node (lf 10920940896786378440740) (lf 123159531028564) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040714383) (lf 738668408778031118) (lf 16040714383) (lf 16040714383)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 126457260564582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1071955127135223822) (lf 16040583343) (lf 16040583343)) (node (lf 139103053717661) (lf 999880487445495828) (lf 139103053717661) (lf 139103053717661)) (lf 2089087)) (node (node (lf 2214830107) (lf 900814493943431196) (lf 2214830107) (lf 2214830107)) (node (lf 4362543157) (lf 1153042462899437660) (lf 4362543157) (lf 4362543157)) (node (lf 108203214782563847118798886) (lf 8781442900588476366880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178789)) (node (node (lf 88521357631641) (lf 1117002670025932840) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 7305703363693911605260) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413930598604) (lf 8707863098672456384560) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1026927928967725100) (lf 13355835527) (lf 13355835527)) (node (lf 15637881001) (lf 1117015867252473942) (lf 15637881001) (lf 15637881001)) (node (lf 134155184283858) (lf 1044913185855406094) (lf 134155184283858) (lf 134155184283858)) (lf 1040503)) (node (node (lf 117110136316053) (lf 1117010368419266646) (lf 117110136316053) (lf 117110136316053)) (node (lf 401449) (lf 806241101060374560) (lf 401449) (lf 401449)) (node (lf 122610245099679) (lf 6493974574551758274586) (lf 122610245099679) (lf 122610245099679)) (lf 9445881518900173848766)) (node (node (lf 6241361941) (lf 900822190524940316) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 639588117464072204) (lf 16711622825) (lf 16711622825)) (node (lf 66527500755045) (lf 8707908125872637149216) (lf 66527500755045) (lf 66527500755045)) (lf 3473719)) (node (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 8707754992490189996044) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1144045712696983726) (lf 1062971565098647620) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878288798956634136))) (node (node (node (lf 9887652997285959254020) (lf 878304193998700596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 806241099718197260) (lf 3020201997) (lf 3020201997)) (node (lf 5839167513) (lf 8781695092272004923406) (lf 5839167513) (lf 5839167513)) (lf 2056315)) (node (node (lf 10671546503) (lf 1144050657881211000) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 135800692441124) (lf 1466531) (lf 1466531)) (node (lf 140752589668512) (lf 8191147086930162090010) (lf 140752589668512) (lf 140752589668512)) (lf 141304358969537)) (node (node (lf 990879889489035404) (lf 9298113862040845713436) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389091357) (lf 8707529812508821061644) (lf 8389091357) (lf 8389091357)) (node (lf 136904835899561) (lf 1071946878650187812) (lf 136904835899561) (lf 136904835899561)) (lf 3227975)) (node (node (lf 99517145063587) (lf 9298185928430976794668) (lf 99517145063587) (lf 99517145063587)) (node (lf 1468229558381068294) (lf 9445795892225754628108) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 892977) (lf 8781713149551467921500) (lf 892977) (lf 892977)) (lf 878294296783290396))) (node (node (node (lf 3288457229) (lf 1035935129162006586) (lf 3288457229) (lf 3288457229)) (node (lf 11142112670088899641358) (lf 1112470481350590478) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14698569883) (lf 8560009907512451268628) (lf 14698569883) (lf 14698569883)) (lf 8389566557)) (node (node (lf 85231410240267290920763402) (lf 1008893188418813980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 1153019922709741616) (lf 1515699) (lf 1515699)) (node (lf 107598678076773038304280612) (lf 9445795899922336022554) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178765)) (node (node (lf 105014032031887) (lf 1008908581716049950) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 7305631306099873546252) (lf 8523358271) (lf 8523358271)) (node (lf 1958123) (lf 999895880608284720) (lf 1958123) (lf 1958123)) (lf 3244383)) (node (node (lf 6912548903) (lf 9298185932829023305780) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 8117261024846317568014) (lf 1695939) (lf 1695939)) (lf 2023635) (lf 878297595452440606))))) (node (node (node (node (node (lf 155653) (lf 963877533244899358) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 9150611983537613340730) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 6051252710184853962766) (lf 1925339) (lf 1925339)) (lf 1859795)) (node (node (lf 270349) (lf 954870336271843392) (lf 270349) (lf 270349)) (node (lf 12819243183) (lf 806241099852414990) (lf 12819243183) (lf 12819243183)) (node (lf 1567303803656110108) (lf 8560027921910960783380) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 6862945485923151052828) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 127555362160708) (lf 1564851) (lf 1564851)) (node (lf 130307766132901) (lf 8117306070738196004896) (lf 130307766132901) (lf 130307766132901)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 8486276985408123666472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 8781370831999322030092) (lf 8523341871) (lf 8523341871)) (node (lf 8389501035) (lf 8117459201921619902512) (lf 8389501035) (lf 8389501035)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 123158389915688) (lf 2483200005) (lf 2483200005)) (node (lf 11879653543) (lf 1117018065336205412) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 9445471634152094990350) (lf 14430134419) (lf 14430134419)) (lf 16712114405)) (node (node (lf 83417800140907063963435012) (lf 123159530078219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 135799618699284) (lf 26941189365801) (lf 26941189365801)) (node (lf 9298154428528259072156) (lf 9445624759837960749076) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 115457138711701987074490430)) (node (node (lf 1946378253) (lf 6862972507520915324956) (lf 1946378253) (lf 1946378253)) (node (lf 4362543129) (lf 1112519965414375528) (lf 4362543129) (lf 4362543129)) (node (lf 131407277777063) (lf 1044923081460056096) (lf 131407277777063) (lf 131407277777063)) (lf 3457321)) (node (node (lf 123708011454623) (lf 1117015864165466152) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 8781442889593360089100) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135037413527748780) (lf 9445777897618454413360) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539321))) (node (node (node (lf 13490266265) (lf 878300895061114926) (lf 13490266265) (lf 13490266265)) (node (lf 12550774947) (lf 1135043460572610680) (lf 12550774947) (lf 12550774947)) (node (lf 1761367) (lf 8707754993589701623822) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 954862087519248530) (lf 136354475827320) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766697) (lf 1112510064977739808) (lf 106114751766697) (lf 106114751766697)) (node (lf 9371954918371161194654) (lf 8560009910810986151962) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658083961)) (node (node (lf 86322065875085) (lf 954873082634993692) (lf 86322065875085) (lf 86322065875085)) (node (lf 16845856923) (lf 8707502790911056789516) (lf 16845856923) (lf 16845856923)) (node (lf 8121032805) (lf 792723698934480932) (lf 8121032805) (lf 8121032805)) (lf 3440961)) (node (node (lf 1859747) (lf 8412580083304722071596) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 8707854071681992327180) (lf 581699) (lf 581699)) (node (lf 8657952877) (lf 1153049056546455620) (lf 8657952877) (lf 8657952877)) (lf 878307490654584856))) (node (node (node (lf 112161730035853) (lf 123158390014004) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686285) (lf 1112510063635562508) (lf 11879686285) (lf 11879686285)) (node (lf 1794139) (lf 6051225691885624573972) (lf 1794139) (lf 1794139)) (lf 17114833147)) (node (node (lf 2214797333) (lf 9297933715856727310360) (lf 2214797333) (lf 2214797333)) (node (lf 101716973625493) (lf 98418102403120) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789603) (lf 990876586591420442) (lf 15369789603) (lf 15369789603)) (lf 141303956119745)) (node (node (lf 52228882915343) (lf 1135030261869674524) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140525) (lf 693631312992616460) (lf 8389140525) (lf 8389140525)) (node (lf 1117020816129196200) (lf 8781641061171104284708) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3260747)) (node (node (lf 99517413531813) (lf 7822284277342989189172) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 6493920524759159963662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380159482921549872) (lf 9445804944504986124382) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 878307490923020316)))) (node (node (node (node (lf 548883) (lf 1116999920575774750) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1117015865776078912) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 8117288046444081840142) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 1204243) (lf 1035935129564659776) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 1112497969141694478) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709890978005) (lf 8117360107336654782484) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 1008898685977034780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 130853897093188) (lf 1564823) (lf 1564823)) (node (lf 1062977070778040484) (lf 8781388857392947822624) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 8412553059507934543912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 8117306059743079727116) (lf 12953575583) (lf 12953575583)) (node (lf 8389500973) (lf 9445624775231123537968) (lf 8389500973) (lf 8389500973)) (lf 3539303))) (node (node (node (lf 4764852231) (lf 1135014319756378152) (lf 4764852231) (lf 4764852231)) (node (lf 11879653541) (lf 8412679184486756958292) (lf 11879653541) (lf 11879653541)) (node (lf 5704933445) (lf 8191147080333092323342) (lf 5704933445) (lf 5704933445)) (lf 16980549845)) (node (node (lf 83418980840616371454885892) (lf 1117009268907638868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 806241100657721370) (lf 4362477615) (lf 4362477615)) (node (lf 1576329145188302934) (lf 9445723839029763080212) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 141304358887615)) (node (node (lf 2214830101) (lf 1008901984511967260) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 1153052358504087662) (lf 12416622761) (lf 12416622761)) (node (lf 9076870068535266394310) (lf 8117459193125526880288) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327)) (node (node (lf 123708011454617) (lf 9150620980841263448104) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 1044912086343778316) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735143) (lf 1044943972181000260) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 109962438312070) (lf 963877534318641198) (lf 109962438312070) (lf 109962438312070)) (node (lf 128655344124076) (lf 9372081032898448162936) (lf 128655344124076) (lf 128655344124076)) (node (lf 122609976533143) (lf 8707854072781503954958) (lf 122609976533143) (lf 122609976533143)) (lf 141303956283625)) (node (node (lf 5838725143) (lf 1117018065000661092) (lf 5838725143) (lf 5838725143)) (node (lf 105564995961004) (lf 1062947929088426016) (lf 105564995961004) (lf 105564995961004)) (node (lf 141302345490653) (lf 738675005847797786) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 121506840682645) (lf 1117002669220626460) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559517) (lf 5903624713299868942348) (lf 4362559517) (lf 4362559517)) (node (lf 136904835916005) (lf 8560081973902582349860) (lf 136904835916005) (lf 136904835916005)) (lf 3195205)) (node (node (lf 55528894308389) (lf 1026930677746794540) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221260487139394) (lf 8707863078881247084556) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 909417) (lf 8781641079862801956934) (lf 909417) (lf 909417)) (lf 123158389784600))) (node (node (node (lf 9961448981879698046982) (lf 1135014320561684532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218125) (lf 1062947927746248716) (lf 15906218125) (lf 15906218125)) (node (lf 14967087323) (lf 8707556838504631844884) (lf 14967087323) (lf 14967087323)) (lf 17114816731)) (node (node (lf 10805780629) (lf 8412679151501408124952) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476296319140) (lf 999897535378866224) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876069) (lf 9445624763136495632410) (lf 1876069) (lf 1876069)) (lf 1157564759124213952)) (node (node (lf 122606352326811) (lf 9298185919634883772444) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389042205) (lf 8559982881516640485388) (lf 8389042205) (lf 8389042205)) (node (lf 8255283307) (lf 8707908128071660404772) (lf 8255283307) (lf 8255283307)) (lf 3178845)) (node (node (lf 810742502202319010) (lf 954873084245606452) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 876635) (lf 8707529813608332689422) (lf 876635) (lf 876635)) (lf 2023669) (lf 123158389817372)))) (node (node (node (node (lf 1597575) (lf 878297596123529256) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 9298276011418640646208) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165199) (lf 8781370833098833657870) (lf 13893165199) (lf 13893165199)) (lf 8121131061)) (node (node (lf 14161191059) (lf 116561655005251) (lf 14161191059) (lf 14161191059)) (node (lf 11745419407) (lf 1112516660839645198) (lf 11745419407) (lf 11745419407)) (node (lf 139103322218709) (lf 8781442893991406600212) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606910172)) (node (node (lf 981886983952621714) (lf 9297915703657241051164) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 1062970470351863900) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 8191147090228696973344) (lf 1892455) (lf 1892455)) (lf 3244315)) (node (node (lf 2214830105) (lf 1008911880922071080) (lf 2214830105) (lf 2214830105)) (node (lf 17114325179) (lf 8781388846397831544844) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590605) (lf 8781641067768174051376) (lf 139104127590605) (lf 139104127590605)) (lf 3482023))) (node (node (node (lf 1630343) (lf 878307491996762156) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 1144037464882528340) (lf 12416589993) (lf 12416589993)) (node (lf 51132995510293) (lf 9445525677347623534606) (lf 51132995510293) (lf 51132995510293)) (lf 16443416757)) (node (node (lf 99516339626131) (lf 123159664312331) (lf 99516339626131) (lf 99516339626131)) (node (lf 401453) (lf 1071955127940530202) (lf 401453) (lf 401453)) (node (lf 123710025097375) (lf 8781713109969049321492) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099734106334)) (node (node (lf 6241394717) (lf 9297942725255005323292) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 5903597691702104670220) (lf 12953526425) (lf 12953526425)) (node (lf 9076870067985174806694) (lf 8781641058972081029152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717)) (node (node (lf 1008911880453079196) (lf 6862999537914772619308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194036617376) (lf 8117459182130410602508) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407411994799) (lf 1044956066809086020) (lf 131407411994799) (lf 131407411994799)) (lf 3473791))) (node (node (node (lf 221195) (lf 1116999921649516590) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 1112473779751305228) (lf 3288703013) (lf 3288703013)) (node (lf 1108007568553853078) (lf 8707863079980758712334) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315284664)) (node (node (lf 14429659287) (lf 1135033563021803622) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 792723697793630244) (lf 483379) (lf 483379)) (node (lf 140752589668572) (lf 792718201376342042) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002337)) (node (node (lf 990879889489084564) (lf 1008922875233206300) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091381) (lf 7305577262904345001996) (lf 8389091381) (lf 8389091381)) (node (lf 136904835915945) (lf 990882084149559332) (lf 136904835915945) (lf 136904835915945)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 1008922876306948140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 8781695091172493295628) (lf 1630279) (lf 1630279)) (node (lf 8657936489) (lf 9445732885811436437596) (lf 8657936489) (lf 8657936489)) (lf 1135014318682636312))) (node (node (node (lf 113261375897743) (lf 954870335869190202) (lf 113261375897743) (lf 113261375897743)) (node (lf 130303739076749) (lf 1153019920293822476) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070931) (lf 720657308803399700) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 828750302635278484) (lf 900806797361922076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 466983) (lf 1112518862144634928) (lf 466983) (lf 466983)) (node (lf 57731139018789) (lf 8707863086577828479002) (lf 57731139018789) (lf 57731139018789)) (lf 3227907)) (node (node (lf 122606352326799) (lf 9372062967922403770396) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 6051252709085342334988) (lf 4362592315) (lf 4362592315)) (node (lf 1941739) (lf 9445795905419894161444) (lf 1941739) (lf 1941739)) (lf 3342685)) (node (node (lf 1026919682631073957) (lf 9298113875234985246772) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1679555) (lf 6051225688587089690638) (lf 1679555) (lf 1679555)) (lf 2007219) (lf 1144021518205829148)))) (node (node (node (node (lf 106663500726406) (lf 954855485616750603) (lf 106663500726406) (lf 106663500726406)) (node (lf 10920940896786848227366) (lf 1026937276695609428) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1071978770998018190) (lf 8117306060842591354894) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7852564565)) (node (node (lf 1220629) (lf 136352865214584) (lf 1220629) (lf 1220629)) (node (lf 16040452239) (lf 1112519959374577678) (lf 16040452239) (lf 16040452239)) (node (lf 9298167940976811344076) (lf 1044916484390289428) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726687)) (node (node (lf 51129505521691) (lf 1008900885000323100) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639465) (lf 1153057309057876060) (lf 3825639465) (lf 3825639465)) (node (lf 108203214755541699262988326) (lf 9445525687243228184608) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309861)) (node (node (lf 106113677910173) (lf 1008922876038512680) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 8117360102938608271372) (lf 1581121) (lf 1581121)) (node (lf 1135037413930598572) (lf 8781650074967428808752) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408249))) (node (node (node (lf 13355901063) (lf 1035935128222482476) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 1135030265761988694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120960574963860) (lf 1062927584633323534) (lf 120960574963860) (lf 120960574963860)) (lf 974951)) (node (node (lf 117110136348821) (lf 1135024766928781398) (lf 117110136348821) (lf 117110136348821)) (node (lf 532529) (lf 1112485875721568288) (lf 532529) (lf 532529)) (node (lf 140202699612319) (lf 720660607338283034) (lf 140202699612319) (lf 140202699612319)) (lf 9408965512754617893054)) (node (node (lf 6241361933) (lf 1008908581581832220) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 7305550241306580729868) (lf 16711622809) (lf 16711622809)) (node (lf 57731273498665) (lf 8781695102167609573408) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 11208532131) (lf 9297969755648862617644) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 8781541968785162420236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1076488969238724782) (lf 1071978764487606340) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 878294296514854936))) (node (node (node (lf 11544002701) (lf 878307492533633076) (lf 11544002701) (lf 11544002701)) (node (lf 7315234853) (lf 1112485874379390988) (lf 7315234853) (lf 7315234853)) (node (lf 8120885273) (lf 9445777878926756741134) (lf 8120885273) (lf 8120885273)) (lf 8523849851)) (node (node (lf 14429708439) (lf 1144052856904466556) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 1044933530847346724) (lf 1466515) (lf 1466515)) (node (lf 140752589652128) (lf 8560081968405024210970) (lf 140752589652128) (lf 140752589652128)) (lf 141304358772929)) (node (node (lf 1302559) (lf 1008923974744850460) (lf 1302559) (lf 1302559)) (node (lf 4362510381) (lf 8781316788803793485836) (lf 4362510381) (lf 4362510381)) (node (lf 128108474212521) (lf 8117459195324550135844) (lf 128108474212521) (lf 128108474212521)) (lf 3260743)) (node (node (lf 125905424130211) (lf 1008911881324724270) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007486189767) (lf 9445804899425009385484) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056873) (lf 9445804943405474496604) (lf 1056873) (lf 1056873)) (lf 878296495806578716))) (node (node (node (lf 122893) (lf 1116999922454822970) (lf 122893) (lf 122893)) (node (lf 11142328850567662002214) (lf 806232303759261710) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846119067) (lf 8707583860102396117012) (lf 16846119067) (lf 16846119067)) (lf 8389501021)) (node (node (lf 85232590831888008332066826) (lf 8412426952121298173980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 1153057306105086000) (lf 1564857) (lf 1564857)) (node (lf 130307766132963) (lf 9445804907121590779930) (lf 130307766132963) (lf 130307766132963)) (lf 3244301)) (node (node (lf 122606218076303) (lf 1035937876062027806) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 8117288045344570212364) (lf 4228341807) (lf 4228341807)) (node (lf 1925347) (lf 1044931877553078320) (lf 1925347) (lf 1925347)) (lf 3277151)) (node (node (lf 6912598055) (lf 9298023806540972556346) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 8559982882616152113166) (lf 1794255) (lf 1794255)) (lf 2023603) (lf 878300893987373086))))) (node (node (node (node (node (lf 155655) (lf 123158389833758) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 9298194943326812946490) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398220994) (lf 6493974567954688507918) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1859763)) (node (node (lf 401421) (lf 963877535526600768) (lf 401421) (lf 401421)) (node (lf 11879702671) (lf 1112485874513608718) (lf 11879702671) (lf 11879702671)) (node (lf 1567320846287716380) (lf 8707601874500905631764) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141304224719085)) (node (node (lf 102814874558611) (lf 7084306414808068325404) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466535) (lf 135805256138820) (lf 1466535) (lf 1466535)) (node (lf 134705812644005) (lf 8191093047033168429088) (lf 134705812644005) (lf 134705812644005)) (lf 3260687)) (node (node (lf 8191210140627843104918) (lf 1008901985317273640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 9445453618654073847820) (lf 8523341855) (lf 8523341855)) (node (lf 68726792478821) (lf 8191246178216592326704) (lf 68726792478821) (lf 68726792478821)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 1026927928699289640) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289447) (lf 1135032463845720164) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698569875) (lf 792711604306575374) (lf 14698569875) (lf 14698569875)) (lf 16712114389)) (node (node (lf 83418980732527781374738436) (lf 123159530987604) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 1062947928283119636) (lf 35737416622125) (lf 35737416622125)) (node (lf 9298167940976408625308) (lf 8560280123490093989908) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358985967)) (node (node (lf 51129237069837) (lf 900815593455075356) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 1071986465699643500) (lf 8120705081) (lf 8120705081)) (node (lf 128108608413863) (lf 1062937480237973536) (lf 128108608413863) (lf 128108608413863)) (lf 3522857)) (node (node (lf 106113677893785) (lf 1135030262674980904) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 9445525676248111906828) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 8781713125362212110384) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 11275534470) (lf 878307492130979886) (lf 11275534470) (lf 11275534470)) (node (lf 15772115119) (lf 1144050659827368056) (lf 15772115119) (lf 15772115119)) (node (lf 5839151175) (lf 8781541969884674048014) (lf 5839151175) (lf 5839151175)) (lf 2023639)) (node (node (lf 954862087519273109) (lf 138553499082876) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 864788446912544936) (lf 1112511164489383968) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371954918371161129118) (lf 8707583863400931000346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577)) (node (node (lf 121506572230805) (lf 123158725361692) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 8781289767206029213708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258153) (lf 7305703376888051138596) (lf 7047258153) (lf 7047258153)) (lf 3522881)) (node (node (lf 1351717) (lf 9298023798844391161900) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8781641047976964751372) (lf 1630403) (lf 1630403)) (node (lf 909421) (lf 1071986461069115460) (lf 909421) (lf 909421)) (lf 109964250251288))) (node (node (node (lf 1171471) (lf 1026927929504596020) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 1112511163147206668) (lf 15906250925) (lf 15906250925)) (node (lf 6376104027) (lf 6493947549655459119124) (lf 6376104027) (lf 6376104027)) (lf 16980599019)) (node (node (lf 88520954929301) (lf 9150395792063801491480) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702591025301) (lf 135801497747504) (lf 134702591025301) (lf 134702591025301)) (node (lf 15772475619) (lf 1062934181703090202) (lf 15772475619) (lf 15772475619)) (lf 1157564759124410592)) (node (node (lf 88521357615255) (lf 1144037461124431900) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389140509) (lf 7305604284502109274124) (lf 8389140509) (lf 8389140509)) (node (lf 1117020815994978472) (lf 8560289139485441769508) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178841)) (node (node (lf 125905692598437) (lf 1008911881727377460) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 666610814739972110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007733) (lf 8781713156148537688168) (lf 1007733) (lf 1007733)) (lf 109964250284060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014319085289502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1135030264285593664) (lf 15503515783) (lf 15503515783)) (node (lf 129757137707148) (lf 8191075022739054264334) (lf 129757137707148) (lf 129757137707148)) (lf 8389599349)) (node (node (lf 1812111379) (lf 1116999922857476160) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155279) (lf 1112510063769780238) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510733455517) (lf 8191147083631627206676) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228)) (node (node (lf 981871590655615122) (lf 8412471988117571960860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 135805658841156) (lf 2023615) (lf 2023615)) (node (lf 1099005867797004452) (lf 792721499911225376) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3277077)) (node (node (lf 1318945) (lf 8486340035802906968104) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 8191093036038052151308) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 8191345257408394657840) (lf 68726792429613) (lf 68726792429613)) (lf 3244397))) (node (node (node (lf 1171591) (lf 1144021519011135528) (lf 1171591) (lf 1171591)) (node (lf 128104984289445) (lf 1026943874570682452) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241820741) (lf 8560081961807954444302) (lf 6241820741) (lf 6241820741)) (lf 16980549813)) (node (node (lf 83418980840616371656237060) (lf 1135023662652096523) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477615) (lf 135800021352474) (lf 4362477615) (lf 4362477615)) (node (lf 1576312102422495262) (lf 8707863083279293595668) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 141304358756543)) (node (node (lf 51129505521685) (lf 8412499009715336232988) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 1153057310265835630) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266394278) (lf 8707755003485306273824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522863)) (node (node (lf 864779649745649816) (lf 7084333445201925619756) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 1062926485121695756) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927727) (lf 1062958370958917700) (lf 7449927727) (lf 7449927727)) (lf 3359103))) (node (node (node (lf 13423149208) (lf 123158389964846) (lf 13423149208) (lf 13423149208)) (node (lf 128655344107682) (lf 806222408020246540) (lf 128655344107682) (lf 128655344107682)) (node (lf 1108007568553951430) (lf 8781641049076476379150) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303956185273)) (node (node (lf 10268893331) (lf 1135032463510175844) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961000) (lf 1112518861070893088) (lf 105564995961000) (lf 105564995961000)) (node (lf 123710025212065) (lf 8117306067439661121562) (lf 123710025212065) (lf 123710025212065)) (lf 8658067521)) (node (node (lf 121506840682637) (lf 1135017067730141212) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140539) (lf 6051198665889813790732) (lf 8389140539) (lf 8389140539)) (node (lf 128108608659657) (lf 8707655926492527198244) (lf 128108608659657) (lf 128108608659657)) (lf 3227973)) (node (node (lf 55528894341157) (lf 1035937877001551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459212463387459588) (lf 8781650055176219508748) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1056879) (lf 9445723866517553774662) (lf 1056879) (lf 1056879)) (lf 1026927927625547800))) (node (node (node (lf 95668115988614) (lf 1144021519816441908) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318390243469) (lf 1112518859728715788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853203) (lf 8781343814799604269076) (lf 14832853203) (lf 14832853203)) (lf 17114816699)) (node (node (lf 101715631349909) (lf 1117015863091724312) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296319124) (lf 1044933531652653104) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 59930162520133) (lf 8191345245313766752282) (lf 59930162520133) (lf 59930162520133)) (lf 1157564758855778496)) (node (node (lf 88521357582479) (lf 9371972895929856196636) (lf 88521357582479) (lf 88521357582479)) (node (lf 8388976669) (lf 8707556834106585333772) (lf 8388976669) (lf 8388976669)) (node (lf 16040960235) (lf 8781695104366632828964) (lf 16040960235) (lf 16040960235)) (lf 3195229)) (node (node (lf 1026915284316102818) (lf 1144024268595511348) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 876555) (lf 8781316789903305113614) (lf 876555) (lf 876555)) (lf 2056437) (lf 1035935127148740636)))) (node (node (node (node (lf 1335443) (lf 878300894658461736) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 9372062987713613070400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16040845519) (lf 9445453619753585475598) (lf 16040845519) (lf 16040845519)) (lf 8389566565)) (node (node (lf 10403111059) (lf 15034024131) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1062947927880466446) (lf 16040452263) (lf 16040452263)) (node (lf 123709890928797) (lf 9445525680646158417940) (lf 123709890928797) (lf 123709890928797)) (lf 1139548161054703836)) (node (node (lf 1286173) (lf 9371702679952213475356) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 1071977669606621276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 61029942616135) (lf 8560081971703559094304) (lf 61029942616135) (lf 61029942616135)) (lf 3277083)) (node (node (lf 4362346525) (lf 1026930677478359080) (lf 4362346525) (lf 4362346525)) (node (lf 12819226783) (lf 9445471633052583362572) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 9445723854422925869104) (lf 139104127590573) (lf 139104127590573)) (lf 3359091))) (node (node (node (lf 10134610055) (lf 109964250415148) (lf 10134610055) (lf 10134610055)) (node (lf 128105521225897) (lf 9298185950421209350228) (lf 128105521225897) (lf 128105521225897)) (node (lf 121510330785941) (lf 990869989521653774) (lf 121510330785941) (lf 121510330785941)) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 123159665205334) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477609) (lf 1112519960179884058) (lf 4362477609) (lf 4362477609)) (node (lf 140202833862815) (lf 9445804903823055896596) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099734106302)) (node (node (lf 1946329101) (lf 9371729701549977747484) (lf 1946329101) (lf 1946329101)) (node (lf 16711688377) (lf 6051171644292049518604) (lf 16711688377) (lf 16711688377)) (node (lf 1908841) (lf 8560289137286418513952) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 1008911880453079192) (lf 7084360466799689891884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119024) (lf 8191246158425383026700) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140203773452463) (lf 1062970465587003460) (lf 140203773452463) (lf 140203773452463)) (lf 3539327))) (node (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 806232303625043980) (lf 3288702989) (lf 3288702989)) (node (lf 9076798001593970114710) (lf 8781650056275731136526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531563521933496)) (node (node (lf 10671546515) (lf 1144040762276560998) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 806241101328810020) (lf 1482931) (lf 1482931)) (node (lf 123709958095008) (lf 7305703371390492999706) (lf 123709958095008) (lf 123709958095008)) (lf 141304359002305)) (node (node (lf 990879889489084556) (lf 8412670146501176623132) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3959791645) (lf 8117234002149041668108) (lf 3959791645) (lf 3959791645)) (node (lf 128108608430249) (lf 1044925280483311652) (lf 128108608430249) (lf 128108608430249)) (lf 3162439)) (node (node (lf 88255274414894044227608580) (lf 1008923975818592300) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229559387742274) (lf 9445777877827245113356) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 893033) (lf 8781695135152958406748) (lf 893033) (lf 893033)) (lf 1144021517937393688))) (node (node (node (lf 927837191354310790) (lf 123158390063162) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1062946280693858444) (lf 1153057303689166860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846151899) (lf 7305631310497920057364) (lf 16846151899) (lf 16846151899)) (lf 8658067565)) (node (node (lf 1269787) (lf 7822131141761518780444) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 1071955129416925232) (lf 516135) (lf 516135)) (node (lf 64328745918533) (lf 9445777885523826507802) (lf 64328745918533) (lf 64328745918533)) (lf 3547567)) (node (node (lf 122608365609119) (lf 9372080982320913285148) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 6493974566855176880140) (lf 4362592303) (lf 4362592303)) (node (lf 16040943843) (lf 891809487940780080) (lf 16040943843) (lf 16040943843)) (lf 3162463)) (node (node (lf 1368103) (lf 1026943872423198772) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 6493947546356924235790) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 878294296917508126)))) (node (node (node (node (lf 1409392645) (lf 954855485616971816) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786848227364) (lf 1035944475950366804) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14430150867) (lf 8560027918612425900046) (lf 14430150867) (lf 14430150867)) (lf 7852564533)) (node (node (lf 29139004497941) (lf 138551888470140) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 1153057303823384590) (lf 131403384938639) (lf 131403384938639)) (node (lf 8265136760400524181660) (lf 1062930883168206868) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457138711704186634747998)) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 1112518865231642718) (lf 3825639449) (lf 3825639449)) (node (lf 131407277777123) (lf 891800691847757856) (lf 131407277777123) (lf 131407277777123)) (lf 3375401)) (node (node (lf 123705863954589) (lf 9298113868637915480104) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362477601) (lf 8191147079233580695564) (lf 4362477601) (lf 4362477601)) (node (lf 1067481769849749676) (lf 9445732861622180626480) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1116999921515298860) (lf 13356032135) (lf 13356032135)) (node (lf 11745468579) (lf 9150611998930776129622) (lf 11745468579) (lf 11745468579)) (node (lf 134154714497172) (lf 1071934784022282254) (lf 134154714497172) (lf 134154714497172)) (lf 974935)) (node (node (lf 810733705035423890) (lf 1144031966183538774) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 97318524526761) (lf 98417028661280) (lf 97318524526761) (lf 97318524526761)) (node (lf 140202699579551) (lf 7305631313796454940698) (lf 140202699579551) (lf 140202699579551)) (lf 2105473)) (node (node (lf 88521223397525) (lf 8412553052910864777244) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 8117206980551277395980) (lf 1531963) (lf 1531963)) (node (lf 8121032807) (lf 8781713116566119088160) (lf 8121032807) (lf 8121032807)) (lf 3309885)) (node (node (lf 1351843) (lf 7084387488397454164012) (lf 1351843) (lf 1351843)) (node (lf 1153027619828400288) (lf 9445624755439914237964) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1144045712696787118) (lf 1153043558988234820) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 878296495538143256))) (node (node (node (lf 13691486349) (lf 109964250480692) (lf 13691486349) (lf 13691486349)) (node (lf 59926403915789) (lf 98415686483980) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120868889) (lf 8781713106670514438158) (lf 8120868889) (lf 8120868889)) (lf 8389615675)) (node (node (lf 14429642887) (lf 7822122132363240767512) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 1112516662316040228) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 8707655920994969059354) (lf 6913040483) (lf 6913040483)) (lf 141304224751841)) (node (node (lf 52229017165851) (lf 9371909845535072895004) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362510365) (lf 9445399575458545303564) (lf 4362510365) (lf 4362510365)) (node (lf 136904835670185) (lf 8560181053094384680996) (lf 136904835670185) (lf 136904835670185)) (lf 3162443)) (node (node (lf 99517413499043) (lf 7084387492795500675124) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 5682263785514463297550) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657903665) (lf 8781695136252470034526) (lf 8657903665) (lf 8657903665)) (lf 878297595318222876))) (node (node (node (lf 3288604687) (lf 1135014320964337722) (lf 3288604687) (lf 3288604687)) (node (lf 11142328850567662002190) (lf 1112477078420455438) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1810525) (lf 8781370836397368541204) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419804)) (node (node (lf 85232590957989897477251082) (lf 9150296715071022415900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 135802974158916) (lf 1515687) (lf 1515687)) (node (lf 128108474425509) (lf 6493992592248802672672) (lf 128108474425509) (lf 128108474425509)) (lf 3260685)) (node (node (lf 122606218043535) (lf 1008922875367424030) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 8191075021639542636556) (lf 4228341791) (lf 4228341791)) (node (lf 2056427) (lf 1062946276330995760) (lf 2056427) (lf 2056427)) (lf 3318163)) (node (node (lf 11342766243) (lf 1008922877246472250) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 8707556835206096961550) (lf 1925327) (lf 1925327)) (lf 2056419) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p31253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc2bf834700e93b9e20d8ee69eeb3b4c1d382c3062e00dc0374f6d81da3db27b9c3ad1edf00c47b74f71874e0a441674f6f80660c5a7b6c0c10022011a739ce73042d3dae11c804e9ed315ec144824a9ecf19f4243429f80720a7c0394f658a9e16e27b1c62b0d2d3d8619680be9ebf05e418b4f5d88de182a7adc23b062d3c8e3768f230ddd1c4e3d487129eb30a7479d4f57802e030a795c57d1e553d562b3856509c214d27a7c47902fa3d3a7a9c3c9080d3d467a8812902762f7a7a8cbe902422fea6fdc2d91bf51dce3b987910ea13d3e79b810e99df33bc5e0812916d533be092813d19dd19b633686b885330a6418b4f4d818605627a5c02f008d0d1e16c8393068d3d267a48131023604d45b44f499e9204f40948b609e932df40928cc09c7f190471f4f4785b20d1a7a2c2691e8706fc12744538c8e114a3c5c7a10f153d060da81b1066a0eda79fc335008d3cf611880f1008d3cee2bd85be9e73004c0f74f37802201c2797c29d0af63cba76ac0d11da93bd60be8ef48c6f18dc305470d8f321c32388c7110f4e1d2a79ac1bf03e13cce1e5857d080d3cc6017804a9d67191c75945778af215dc3054f2f84a2004c03b4f2d88f20442795c1c504a13b7e2688ede9e531acc2634f2781e608c40274f258d5616fa791c6230d2d3c8613480649e3f0f2c3054f1d8af63c6278dc57b080d3c661348e6c9e2f06fc0f64f0d82823c3402f4f15805e01ca789c33507693c460098ef89e1f03c418b4f0d87ee043a785c0ed00913c060df8f008e031d043804f09805e3c1e14e80729e0b1a9c2df476f8f521dba781ce2d090d3c0613481ec9dff11b435584cd098d3bf631686909df7024c34c4ef98af6094277bc02f00e13bd60498ef388f2043a72fc40b1cbd3bc6323864309953bbe1fb83f31ddb191c32184c09dd70fe414a81c304953ba618386070a5d3b9e14980729dcb0b7c0f847178f221c5a771c1bf04ed3b860df82509dbf1aac2634edd837e07ba76dc3ab07620c5a76cc3f51daf0b7416d801c9c4f10247134ed58096012419c80f49da705bc0b98316899307ec47344c589920ff42624ed187fe10142614ecf81b21142742c643072a3a1235cc6430d713b3633586909d97197431d86c30b621a82764c2d7016e0cbc1774ec786020bf40c64ec5871e0eda32ac6410ca9110e32084428cb3190432c4ec3866a3a6619980468f5f3a643d74e198c823862760c33d1c313afe3d887ae9d7b021459c4ebb88d6059407e4eb983560eea3a6c7a90e993ade07e8eb59c0a1bea221c55f08853ace20f84529d631c043a087548e7b1ec439e4eaf97ca01f45a84ead80fa3022755c12718d13aa610285309d4f13f43054ea581423272751c6410ab6194a740c6411d013a861cc85bc9d3f02ec24f4e9d82762da235ac6430cca1ad274dc2d7065618bc1774e998f621e6a74bce8f04391c963ca87249d2b1d143cfc7a10f3d3a4e31586929c9f01ac72742f385ae0bca748c6650d213a3e39287950f45062616b832b05dd06160c2830d03113a3631786929d1718bc3a3c6650d251bde37b87469d13138428547978c82189474382ff0ca51be632086290662194a2f5c6f90f2e17aa743c4e10a611cce3d687329d0b19bc35c47378df21cdc17c4e838e8a1c8e3d087228f0f1ec43c34e818c46194a3c9c7950f2539fe30183169cfb19943054e7b8c860e6435c86bb0c0639e614683169cef038418b4e7585b2190c337860a85db0b5c17642f185ae0bc2739c7870f621c7a738c5751cd939be0a681b89cdb06fc1254e6b9cce029a734c1bd0421399e3a8870f8f221c3a34cc473021d0bae16b82ea8d2b1a642f786949ccb191c06a841f08a1398e320862511dd269632089a48a27191410484e90a5d143628685f10a250efe217843317d10eee1df82fd07753986049810e9cbf053c02f4e5d8dba0e3c35c4e5b8296017a72cc3af07520c5a72bc275081a01823c7c78f0e9f1e643a74e5586160eda729c40b02a2017a728c3370cb11da63a687a90ed1393e1408e4d85f21cac3d0873887c70f1c1f14e4b8c82110e19d8658887b10f42f984429c9317bc300843a9c8f09bc030472d8f2a1cb2722c2dd01ae37f2721c2050a6523be19d865691d323a44774e41817610fa71fc33d0cb1269619e865693472694475c9a308b22672474c8eb08b223a271ec20d09c214ba71dc6250ca138e603880730096012406e8397067237f271bc3c30df61d2c1e7842b00b6045c2524e35851216f2719c32b077138c62438e2f8dfe38b63c887729c570f0c27c83d09c530f0c27c802907a1389e2ba84069c4b15bc2034e2381da02fa710c02907860f440ea8e1f8ea61c763bf871c88eb11d43054e1d872e0c5a70dc479080d386631186549c2f00a410a84f503a5385614380729c2708e40254e11867208f2707c33507791d5e3d387569c1b004c0254e0b845a012a704c2330095380e1cd86651c051c0e3d387029c0f03ac18b4e058f4e1c42701c643096e1b5435c4e01816200726ffc4170b8137f63228205062d37ee1ca866f068d37e630e858b1bd937de0ee801c9beb0cd40d380f49be7190c2db8df1841a14d213ec5af03fa09f24d6c5390a8e26b26f7c2050a5d37b629c84df09f537ae06a84509bd300f41f348e789be146a0ecc1d900390c9618d832511cd) (ReplayFast.packedGroup 6 0x10242cf509982f205ec3d89097862e42560788f4aa12700bc70a4769879e1da42304f5b84523d6a7e1ce051f854246143901e9ef301c47bc8072a11f0cbc17740a78866029c73383cea0b7416c02d508d837e09ac0f7508b805e3d6214cc29505313de61cb8f78a11300bc7055087884a114a842c1472107024c089508183c6007283fc15f08d603f27afc17b1ebd41f62b984069ce707ec73984c8a0f703c47b7507983860c5a83bc7370e3e0872838c3c720e1029e21980a69d6f051c75b403f807e0c5a053c0e5014d3e7e0df8f9ea0eb071427545238826148a839c40d04ea0192031c40d04da018a838c56f1f1141be206827300c540ee314903aa0db05943d0506b8506092a834c04b20cf004c8285065817e18d406050638cd60d1a0bac17508323bda830c41b053e3b4c77b505f89a6128a82ec1c30039416e75883d08ae715cc82cc5710c15415e05f80c10c6a0bb282ac4d112a9414e0e2850ea0a307b40f7850905dd413e34585a0a09b1d6c3b8504b88920f62824c62f0b45411e7ae860b0ae6101a81bc41b0ade141481b504584ce167a821c29d04a1410627683d0a07f1cec3bc503d88fa0d14089503b8662195281cc01703dd40de76f902ca06b15d4133824aa06711ec3055031853a39c2817c7890eca13ea816c4090b3640ae3468f538d0a3d747a9860a9fa3047c7e850298ade09c42cf5027881a40961368060a0471de425747a787c61e9c1f05021882a01ca80fc26704720b2a80ec433079d3c1e20d8f06a03700bc80cc28700de405e017819b02e605bc80ac7b1008d404e343860aa0231024807c68b0b35403627a83d0a01710d41e74ff784e23fda804c6f10dde199435e5007872a19bc35e4ea78a063a9a802c4e10a5d400e1f983ff0b3d40060388037062d3ffe3a88ffd8e1e02b27fdc71707e13fe62b7859e9fef08b41658f7105a20a3477fceff1c0f03cc7034ff5889a03827f9c46709093fbe27a8fee9fe31d5c3a54fef87a2145c3a5875707b53fb6282859e9fd70e447a34fe9895e1df43ae4fe78766134416682d1050a1ec407581711f653f9631686929fc709bc02e4fe18466011a7efc6ab09813f7620d8f089fb7023c09180fc9fb319c41a34fd7862e3f5606b80db00393f4e1f4804a9fa3023c07e4fcf802201227e6c2651ed13f2e3a584690e71386e20b8e1a9f9300d400e400f849609340dd833f001e1c540804fc78eae0f627e2c3f300bd3f0e3b684849f833dbc0234fbf84d201727dec26500b93eee08b805c9f7310142dc4fb785120b3a76fc1c11dbd3ed61d981ae9f670ecc0db4fb1827e39827d7c239059d3eb61448fab87660b3a7d4c139003e016a7d3c13f1d6d3e962958e688f2b11e43ca4fa3886a0f4a7d0c0eb0f613e7e13181ee801b3814234800d01f93e7611682ec9f3710c4242400d801a1ce27ccc4691f2f023c0804f958a2e0f6a7c9c22d05a13dce0768f59845a011a7a7c3a71ee53ca607680469e0b11ac3d04eff9ee6011a774c41307c13b8e20d8ef69dbf13fc28f84ea85270a4c20d80749d770ffc1254eb781260302720c525042138e62bd8ef91dc60932291c52307c5239e1f4804e8f63089411a83168f5b105401d80708f5708bc16847a9806a0f1c7c347a7805e38e23d0c01f1d6d1e661318f928af315e47824795882e3b7a3c8c4171e511e1602a8eba899318f426447838c6a3902351c63d11cd147631e851c8a3718f428d43cf87860f3a1e9c3c307a50f361e183cc87a30f0c1e8434185aa0d02325c6390c9518ee31d86a28d4b18ec352469f8c761a7a350c63b0d4103ee02a80fa8203015408040ff80aa03fa1ebc3c507ad0f6e1e283da81fb015407e42e385a60b8a036c05300d90f661e283d880b7014402d477f88363d623a4c4191e9d1d0620b8efe8e5f1d2439747278e921c9a37ac7a10de91c663a087188e771ea439d47778f2a1e123b5c7ad0f551d963d687828e531ec4394473f8efe1cfa3b1c7910ed5003e3cc800e8eb71e643ad47398f4e1ce2379c7a70de51d863d3877687e31d941f8475f8ec60fc239dc76107e11ce63af83f085f31cec17c46f58e720be2007c6f5001d1bce379800e9d8319047604ecb870a3b2a754c6451d513b3e2128ece9d470cec75147978a9a1e5a743c6451d0d39763218e5c9c77190471d4e518c823942477c64111dd38f63228e3c9c87191472143e7878e0f9a6f4c3c71bd10c9619383248d7b190c35e46b78c861ada214c3c90851195e32086568ca7190432946518c82194235dc6430d75026e16e809a85df0b5c17745318c8a14c26f8c6451be114d632285348a5b19142964def8c8a37ba297c6450a5d14ce322853287cb0f1c1f243e1878e0f82275c3cb09d537ae3238dea889f191c22744578c8e115a228c64708a111563238454853f106c14f45fd8bfa3ba2738c26b1ce1398e2ad8e629f270a1c0b4807507fe39b27c8c03b082a38523bec7910ef93ade028811f011e3adc02d4245802e09140894f8f84c639b2077c31701de3e3617280be9f1707b431981889f13104c2034f5d88e23d727c3c1bf00393e1611a822502d6059c18b4f83862e3e060798235008d257e34e895e9eff03b47bacf4b046a08947698f75035d3df622483f107b21d843d487589ef70fcc1fe849e9ef30a2c18b4f7784c60a1c0df82491cda)) (q (ReplayFast.packedGroup 6 0x48407e5121805a01b288fc5291bd1445e01383cea14f096448f85891241238e471809f11cb26ec2c489bc91c723942c488e2a03310141fb859a9f0718548534f758a9615045144f2f880a0ff473dc6450c8616e2032c3f700c9384612e8b88947710141fe86db0b7128ae77c8f2b05b63d722dbc5b70dcd23a64748a2b1476116c5184a2b88be11745154d6f8a9e3a1a4cbc9970a8e152c5124997933615144cb4d6788922e7a149c47108e60fdc20083fd053a0a4c0d98fd91cbe38e20d9c1b322063cba6b0c15d09851cee233873a894f00b41ed44a189420fdc2534d5f86860d1435b4d5781b603440244cd18cd6040a007c04900960804708400d801a342488f8cd11aae003c0304d5784ca33426a6ce2d0915334600691331a113216205909e95bf1d843a54add82ee05c43d8495f82861a621f8c44907b300b41ec400d801a0f0c6ab400d99a22e440438d4d00fa307c88b8d6f15ba05d46b3895f1ac2119c028800d190a44a41f88e2d20352b762b58f831ad9257e6688b91010e353403e8c1f15be2b7480c8f75203233445c8807d183e05d46b380871a9a445c6b7802f22522b7c56e80eb01e63de420a8d5f08aa11244ae81a309a601bc6b88e7b12bd3e0e0178adf15ba15a41338287049a01bc125839302de070c7c1501999a22e4403e8c1f010e35340178adf15ba4062244cf99015a0d54244511b8cfa12227edc4691fb544662ba824e99a33344890501b88623fca668ce5f1ac2003464291292036307c0ba8d6708ce44641f98ef71aae05740b4843519a2121489b8fdaa233018413285db1a99406e72f8d610106353433e826522360182006d01b1ca635840068d0902964464031867d1ad944868138d6c801b00340408c1e801b00346b38adf15ba00bc20c818100e205fc84a911f8112353288cd01b1cb6052c894911f2242334460f809302d23c32006d01b1ca635842339129227205140a58cd11a1201540af80891a9a09cc6b6867d090e1db4006856b1ade0a2488c5139a036394c6b0912900c6355c6b683c3085e12143b8874f079e0f3400185890b06439289bc7190ee9406e80d8b90a25b1bec02d501ba25a2b7c56e808700fa02146a68c1f20363422896cadf15ba021c03e80851a9a307c7bf8d08a2570f3c3b98484a25344b4684912b022e44dc5c8805f1ca60fcc6b091291a9a020c60f8ef702d204a466851299ca6358408b80ed15be2b7489a81af02523344894816b02ce405289bd12d1a1244ac08b8adf15ba021c03e8d4d1efe307a89ac0ed074e0eb482b8f6f01224052896d12d226702145c8512da256394c09a8d60a257045c642912b172244b4684812f1ac244c6205805ea25b3214896813b1ac144be0b48ef6a25b44ac72f8b90a25704dc6425129806a00bc60f809315be2b740a280811a1203b405f8f0d02d63dbc196912787d6013a892c049009603443d851239f8a3c52890d12100b9447e02e911f183e448613280831a99447e2058d6108d20fd41f98ef71e2a0174243815d005e11a43b68e0501fa023488ec23f0039003e2058d6104e635b433e82731ada0174007911b1a1202041438c1ea237017408b840b1ac2355c0a58141190a334421a8469091201a63b8874f2015003e08b8d570786102c6b083f907e63c5460f8053010234240a58141190a3344013843508d2023c33e84890eda38147ed8069001d09ce2068272a233020460f841b1e29445e03e8c1f222b00bc77351138bde19522d2c55f11dd16762ce83f90b494446106852ea21f199472ec4b31cb9081e00e8ed7040e0c5a741ce830749387630185f7041a3872886c6670cd2101a885c3850d41442629d86a28a470fa401a8522a20f1bbc376862311dd44162bd8f8ea2070e247a3510183560ee2810c03b204143fe32e86a0a1fb18bc3358f4705fa0e4473882eca1f717b42fd843e8207040c1a350f98ade168287bc6650d7143d62338486a17b11b420b84069eef0f1485e4293850e15ec20d8ee70526101c00981691eed37fe3558dfe9eef3f6477c47998f323dda879c66b049d43c613181bf080a11cc2388e6d049e0a147a350ef84de0192875c3ff1da213041cd86b6a147428c73044fb842e43ac27d50ed828611cc24f50eb8eca1c82874c405093d439e2668fde82a305440324fdf882e3f7a872c3f11c5a120a871c13f02da3982870c6410ac541662d2859f0cce416286fc68b09a6128c202859aa1bb0ecc16850bd9f2a15ac85e50db8d16127286cc4690e75435e20883e2a1ab11e40c550b1812642c2869c57b1c3543462b785bea17318cc85c50438af6410a867c091062d43363358f46a15f10bc8574e178052385a0e9ce1f03a5432e00e80b503e5430e13290c2a1933de4863c17f00e1431600880c2a1870a1c030807307f2004c125447788ee15fc20350c1883201c285fc02909f20f4a85ec75b0ebd42ee0a2805ea17307ac17650b78ade42d635585b8a1673bdc1cb8f14830310640c08ef6a163091400e50afa1520f3a3d3c415006a1e9a856c40b0292017a855c435201642a63b98ff2a14f0c843254e17a01a387c70b40a7811e009c053507f811e41fa852c66f072a1ada851c3930225402e013900aa14310640be8ef684e709cc03050238e26408a76aced50091427e1328060a13b10bc2425095805e3de43d89094a137) (ReplayFast.packedGroup 6 0x43ee19082e28a3b137c28e4f4384d63d0a878c7b30c7509d6282840d04ea3fe2861c06107e6430a86dc469023a03f286bc13508ce3d9a862c023079d35862228d60a0db06fc124501d879e40663b9848288a303742284f898a0a16727bac09908513cd63b88f2f8e9e0f3276fc46d099a436a763c46d1c4d00fe01e803e9c573cd413b4d67878e3e22515c03b082a0f824e3c3350771270606a8452937f1d943ce49bd8186005c0f849b7a18a011a4dac05b0dfa1d3c80e499b8242023c3c24999896e0e6c35d48e391c6306c60f84f11841238e47184f509f23162471cc3d09e630ea470c45321ae114238bc1bd080200cc00e47079eea266c29f89988dd727342a289d089232a841708ad6820345045d140db9ace2e6a036c06d138e26f41a489c080db01b44df8355136d01b61a7836113690196036871700ca10141fe80db0dae3cbc37585be81b70194036868901b612440da40db88e611b47ec913711c60a74068818c80db397c47081010e2e0194238847301b601b43838f2f0c621bac515406d820211cc23880db00da019437883ab11c21c5c71c829701da43ec7034e1f9bf6170a708c0d3019e0072470c10100ca12840d386f08f433dbc00e471b810e020c52847178bea0b64471829d0512397c149410180ca03b4080454d852e0a6c18b414f8a1609ac2874101829e019472f833d0cae190489c8473080a0ff4080854d0b7a16e41448dfb049e1c5c14e82931eb91c5e76f84fd04ed0a4e8a4914c82030bbc89c840505263d7416e82d911c6093c144810104ee1c1e34590188527147c83a414f80ca11cc2fa86890c4e18942509019029e0a4c320840507fa1bac71c8dfb0b7d1bae14b829b1c0d040608080411e690a4e03286890c4e12840d385f50c8210141fe82891f561bb42de82050d5a381a080c4011f0d036e6fd91030dd501b61d986f080cb036c1fe8065029a053c784849100da040414990190a06142470f429380ca053c1fe8f0900da0a8c0d9c5db2285040615183f704a643e412c914280db11cc238806503660fdc1fe8405029e3c24248806d0526094c126828921f238448a1406d88e611c403281b301b617d42f683fd080a05340a78f09022e11b423281bf21e2093c757825302022ce45cf8b631732059404780270f0a1c5438b874f0e0e2ce40df824f1df209ac13c914300da00ac7f08ba1091f13c41e841019d5e06fc00f807d00b62fdc61686fb011e1e84702810102ba0cfc0db824f07620eac1358fc1046641b2149c0db07fa1014239847100ca05340a78f090922123c08b846d052623841d98289036e3eac2de86f102ba040c10985550c52189438d49d59d62016a38dc2891df206ec0a7814d091e11cc2328ec713aa1c6c715807d0f422ffa715cb9317a62ebc21984f513e51c6e0a7847308ca453c03e88e5004a074438d871d1c0a1d4c7159132a29f454c3d08b371686453c59d515397ea2ff45fc914f89e63882763cec7229601f42eb8beaa297175c5ac4ec796b601f45f649d5829e27541708c2100fa2e4a4eac2e111cb175c00648e1a28609dc75788e111ca275403e82e1183127561708b8891cb09dc47281b71d8e0bac4dc48e587620bac47248e18c6626e447080a113a90a4e23283f7203243e42768267229d036e1fe840508e601940a6814f1e121244247811708da119414988e3051223a489c80db049e4064135825309da452c8a7d14f17322ce45cf8b5116c6009c0b2808f07a2454638880fca29f01f460c8c270042416a8a6ca8500fa296a8a5ce1f09fa3d748a4c0872291387e2768087228a387c8a351498106293a8a3c0831675387e0418027166e2d0c170821507a2075e70f81d6947713f47ae48e98c8e190447445b79666023c59840db880a01940a6814f052644e412788e3051209dc2db81e7091e036c2028edf1eba0c24237846d1476013c22b855911d1036e1fe840500ca053c78482932272093c471828904ee16dc06d81b703ce0a6c1d8850b0c0e3f0288fc0d9003916de14988e3051201940a784052272093c13b8491029a447c51d85b71e6944e616d81c51eb9447e0c482ef06621bc251dc46f08e610041fe80350f523b5c04d80d9223e3d722dbc23307fa10140328f09052606fc12780db091e238c2488a3b20ea23bc2db50a79682020c5cf506da14e41b40438c26a14f007c02d906d0dfa1d3c1e8914309e244ea51dc46f08da3d74754830908ae06dc51d88e891c7238c515429388e611c403281b38206440c0db406588e211cc1fe8065053a238c14981b30d1640647ec91391455238e20283fd047f191432185c280cb11cc0d88fd9047e11b423981b11d8e10141fb824f049a019400b82db037e0714144829b031a415c18a82eb1eba1a2489c90f92286238c12c8e1184c23842471d0a7010e238c03e8be491c7238c48e50a7a14e2d8c5c48b9916a2048427c8960a14f429c471914581062cc28a1d1431746020c5a25143810e01f4618514184ae096c6a7513f84aa2e4a11fc47303623f6406d8689047d447606b801c81b711cc2368401226e063418a80db01ae4474515423f837211cc23683f708020eac1d9805f031a0c5406d80d7003a06fc11f8277145644e480c4b91972213e45e9513d81062e8289dc087185d44e63448631094144de1878397145544ce5b29129811e))) (q (q (ReplayFast.packedGroup 6 0x3f1c1198d4f00521124939819501ca324c72990af1b2549ce93a92730ed13f1e017804701c6112493a8c931ca6364c21784610ed21d9c0008fc6a4eb009c2198768a4e7324c2178e531b253cf60178f3d028a3b6402f526da4be00bc20c90a1030200dc78a808915e6337c7ad8047014e261c649525fa4da497c68c51c188164702938c419030200dc935526da4da0224937cda10b9a369a936c41b01122bcc1f59174a4d30fd40305247a4d2491a935c23104460c5a934c5db24a33f74922498781e20a62159c17f1e7a4942153c2b3054e261a933c0d1062d499600e80910531498e074809101c149860df810980e60fec1ff8419003a094403780d70211496e01783c7082a3c5476b87a707d2496c9308da10b9a0a746d35261882a3c5401783c71dae1e9c1f4925b0112497e2f08d3aa4b7176c92d525d8bae345a92dc29d24ad49667af8efaa4af175c2e38da2a4ab175c2ec8da4a4a7174c2f08de6a4a347a40c3524fa14209a47df806108160552924c5d7174105fe017817f24913cf60178f3d1ebd49361f483c7246e1e9a172c23105c9492e00b81eca4933cf418b522b882a48aa923cb8301122e8a922c5c71749490e01783c71dad49060e18e40a47f025c08a4ee583763b94056523d88e61292172c2e503d948ee0af846b095d48e62398110a41701549054109872604240c35175805e3bdc8ba8f14a10b11cc8425237805e3b5a91ac38d059948ce0fa8e9b05a148c611582e503e947ee0ad91fb02ad431e0118127090e38be717805a806f00dc863448788d2049c243522f87ee10142d0522d80723de2915c6450c8e00ec1f3522982d20442913c13d026e31e2912c13d1a69488e20f843a936b04dc4da522180b63ac675883cea43f0a3c0b9806ea43b4474027521ba0161c447ed4237875a08dc168521981da3d2a90bd00b1d623ea2822c57520894856698813918f5484e88e9021051e0a2c3d68415078e00bc8f48f4b1dae03c484a91f5242319141f3511d846a08e4810828f05161eb420a83c7222a00bc76b91f507ce1914289911ca41f00bc906c3eb0095411e2049046a3b30fcc8ec520b88d61ce2864c419005e432207fc46b02be03fa904c575050e0932903c02f1c25481616e82d902251ca638f872905013cde20c817d00e11a660a181691e6e1a62901c231008d48063b084aca06711f481951ff805e3c2a7f5c24f1fd6092a8fec01b03d947ee0498114a3f318cc17651f78bde17fc28750019da640028fac64701ba0c5a870c64521c147ce72c82c8a3e315d41278f4320a53bfe80f82d105060a1477f40fb823e03ea8f7c9c705a14476017911d0f6147b6315850ea3d710cc88b51e981d23d2a8f3c0d11ef1457606880f483a700a40e950df827e45727f7c40921bd04660148fee814f0464053502984e240a28b8c4d122e14656365919480cb134c0325101865644027fac029201900f601e8ff49fdb09c47f64fa3804e3e8a8dbc26b236d17061c685c08d4714e435150fb8c2a43ea3cac16d0f293e660918f98899314f42644151881605427a1c5751e8541d636f8ec08afb15f483a51e58c5e3b228f1c0d51d653b3e3238ece9d47189475151d987fe16827e9c0351fa540a620482390a0a07d481481ef037a07042ce868b23c2004c8ec51e187d214d481d8562a3b3476402651df81a2062a8eec4730286128a8edc1a312bd47667608566a3af0e2c15051d58aea16828e9c467095d47462b590e4a39f10bc86251cd8c66142a8e5c2890599455678580ed027e3e847a791549f4f03b47d34ea19d4216e28e4c16b074e06d28e3c4e10aa237ba8e2c093022639841c980ed22a640528e1c0e301553bee0a38efaa383045c02f51bf825e42aa7d0d1bf00923e8402551bf806600c470387b1009d46f653b807d153d46ee22484aea37310cc85f51b7846606fc28281eea36b0cf432a51b382e63d6a8d8c28722ad46be2178ff2a35b102424f51ab8166007284dc575213546a62038f1f87923c7a83fc11920fd469e0a28ef4a34b15ec1264e358af638d28d1c3c508ce1ce2871c47921c53f6634d85b88217042c7ec41d383a60f428d0c41f089d17060d089c68b7717041ff85baa33f024c0865105851244128cec6350176423a351c1fd0b5e1a8a8cdc6110a924666194864aa32f169c35051958c1e152c32551938656464631782eca31f1b8419b8e18a31b02dc07a518b816e054a8c4c22d03dd461e2d886c90cc6442a8c2c3990d7518ee32e863aa30340ec72581f08ed71dac3ce4add95ba011a878c62923011bd637a90f09d070c8c7418216a3070cc417751818662195a8bfc3310c520bb28bec3e707d545ee3a7875ea2f30f1c1e489c09d8b0cdc36d8ec4a2ef05a40a08f0d00be00441f98070a2eb0e5c024804b1aae3b540788201062d45ce0258d571eb545c63578177098d45be19c8316a2db110c71f8046a2d709a40305169865e0baa8b3c0891a4d45960408d26a2c700b47ca5161880600728afc25b00b5286e2188a1aa1870994861515d81263ec423d869920ca10ec0604f338026144c1f14f2b8a5a14cc2ff8f2b1e660c2c23c8f46a2b700d41f1515989c214b28abc02f046a0894769806ea2ab05ac0d75153812e059c087514f865a0baa8a6c223037a07b28a4c09101d2030a89bc5090a02182a899c19f0f59) (ReplayFast.packedGroup 6 0x40640588023091e47ac8628aef15462a84217829924b63232159c009203202c413082b3010a2aec3d342b3804602146398d11005e47ac476875501c61c0402d8117023e32ec3a482b280134064058925d00124a2e12f802f1e0e171c6a8400981624064945802f1e1600241f48f0724ad0026058901924ba4a2c90c8213005e3c1c0ba85c71aa236740048d8aa51700bc04285c7253126f601183d1218a13b44de525da51e02c4042901915764a2c3d3c7a707d2497294ccf071a354a2e017901915762af447680f101d206fc945528f81da42ba8dcd28f23714a5e01189b4a52b08ec1148ed300de0a64949d2632523113c2f9841f05da4522896c11f241644b2947c7550e024a3609b805aa43700bc0798175078e48ac91b921aa4b7496c037528b85320422944c6fd0e9e47aa2bbc405085215da91cc02f01e6418288dc14324713c0621a8467223502460488f00a50f05342505229828611cc91452858796070400e528385ae030a940c20d0a6549fe3158510a4fb1ebc350457f8afe092a854c32b062d2bb65768aad1e0a2a820e9c4f503a540fe0428d18a033021c0584de38ee646ba6edc095087535ce267846d0f2133e6017806e8f1f052c7df4485a0161dcc067c469086a048c24240b1816240fc7ee878f02ea397c2ed8b27196a119c2e38af9085e033c6a8867d203238a265ac5c71b392c9e2e38d948f1f3f740ba8e5f22ee2c9c6cd8d9319be1e3c3a88e2d025246ba3c7cd93085e2bcc57a91eb079e324c014878f1a9d2c9e8bb8175196a35cc2e98cf9085e04a48548b269ae7174c6f14cb59cbe174c6ed4b2796522c9c8f583cf196a00a43c78d7295df2bbc5788c910f1e003293dce0724f33d6c02352779b22361428b8d94a4e70fcc77b527183ca031a936c42b079d05ce20a83e30f5a149c0b9816f24a33d6c703804ea07f40fc5d1d2511745497e0b4895ea07f176c81f525b805e08cc02580eb01e63b4c0d1819b037a493c0f8854f05320842927d19d05de18bc2505247853201ba90dc3c7082a40843d681731da6081c10690db9d9e0f9a857c02f01e623b402383c7082a48ac3d68223246e05cc80040f381e6480a841c38b076d40fe01785d31e0e2f623c7c02f243203b4111823111da3b4c3d6459187a21e3c2c8502f812200727e3c38f0d753e360a2805c9e7b10bc6a44a2d889228b2784d00b086a04bc6a6cd4d0ea13c0604981869dbb057425849bd885626f22c3c2691db90f361e6858709053bae0a2908281af137c817851a816302c47758af501ae171c57c4eeb8bb602245674a398d2e1ba206bc41b0c86191414e857b0b85033e0178269037e018477583f307ea42cc77b8f15003a035c06741d9878e0faa067c1d9019e28e40234a3180aa28c257bc0f11f1928c6235903f247528b607292748ecf001470290da8163496c92387670162176c51642b385663452516cfdd130f171c68d48ed80923f841f5446189f2074a0c0c38d076905fe27c84f11a11033e100823103b102c6017808911da038c2eb85d90b8e033c058817f1ca603c4074818108c235446ce8d8b1b2a00a4224842f0ed1118620d8ee3053e3d7c4c3417f819e171c47680e301123f7451640b181c6071c058804502fe394c0748a311b3a362c6ca844908c128c620d8ee3053e3cf44c3417f81c605fc516cd9d1b163254159c44924e905fe20d8ee3216603440c3845501ea42b418c832f067a135c21e89a3043e1c9c3d2817f086610bc646417f94623e0c4f840cf8b8e17644768089005e106401b8f15145a033c0bf8e5301e20a640c0c6090bea181c76b8ad715d210ec28884f9085e22a20bfd0a102fe33840538c94819f106478a8037249e03c40678af70531033e1198f3108323bdc0c0802f053e0acc0678ed715f6153c9384a3f8d5613343774a2d87d628b251cc32f1e01076618b82691f8d05fe20c8f08819f106478a8ef7006e0604017817f24be486a058cf31067200bc51c83f307f6017c03081d90162033c07a4a399e62088c01790b31dee355c0c38f3d1da928b67988339005e106401b8f1501ea003c72990ae91db022401780470092084c1f58fe10aae17642e3926d11da28b41f9841b00c236746a88d8b04a6002671484f903a61d2c0048e6a945b171c77b8f1502ba05e45168e290e961d8414e8d9d1b16338423591ba945b0a746a848ed805e012402383eb0abe15747f0845524e60fcc20d805f1b3a35446c5844909f228fc4768a3908be135c24b8a2ca4e742cc78a8f5b053a2bda936c02f083249b476b8afb15ee49c620190b4812f025c00e526d8832060401b8f5a9d1f3a3c325525f81e202dc059805f07ea081a90dc2db03e142be01792710bea180c3038ed715de2ba4285869709e219f44674fc79db2018269cc1e5229d261e85981871ded1d9e923925b005e497c7e38d2f130e34e4224876701c63f846858029215e34cc233842f079e1d2c3ab876107ae12bc256815d0b5a3b8c69f50af9a1600a42058e5300be31f408b814923d610cc6638ffd8ea20b840478ffc8ecf112493a8c7d1ca634cc230c42f0ed2118400087671cd71d5c8254987959a00bc20c90a1030200dc77b8f15198e3d6c0ae804701c639ac699921b130e31f2735c40b1ca6017c63e8117004e47ac219808f1cd53f1e92d924724be49b40448d891b36)) (q (ReplayFast.packedGroup 6 0xe4c8f752a5a05208e4076814d008e004482b8267046d4a862ba8feaa1eb008c717c13d1c5e19e487a51c58812411271bc4050949108603e8420892703b4950913488432a045698c5915a6108411c8a99152e008c028808518263dcc952802b1e9e31144ea8c4d136a2bd4267848d0926125471b4421804647141e7874b0eaa1d5c380805b022e2b4c11c8fd3188a2a6454b8057010a304c0769135008e06e4015904b18aa133c268840f084138de71b8e6b18a94716215823915a602146098f6d085e4b226b6c1c304a10dc67a18575037e0cfc2d081ed0cea0b7c1b84a8180fa094c95f822d255e2a046b68a951ce206fc141828505ca0c5c07491c4a57f2a04541c25b00192a066b691b70472096c129807d15022a0c95f92c7810a30126b6c25b15a64b1c3d08d6ca59719e424552c9829a3132963c08504a62b4c03e823918262a5c54c92bea58b024c09f80bea5870fa41f0525d81da013c92e8046a58303a47e052bf81da4af60238f4f05a14aee340860a8bf717ec21d47a184c608b495792a3037e07b417286330a1617e41e585ff09c63fac1258093050a1e82569c0850bae4aec88a8ad30486171c69e52bb810a4aea83dc04b20f6013a83cc3c7006a011c00e80e901e241e295dcad3048601f42eb8c109f6f4a7402d4ad395a63edc95cc23919f93ede0428fb6a56f01f460a52b384c60a141655283862e48741679259871e16fa912c2391fa53ede569910504864aca569c08515a63edc88a82610486008c9128e290eaa171c380928d18fd4896569826104864a5c6384ad39f6e098411c80851e9603c48f4802f222a090c01192591c521d542e3870115a62b4402d8f79244a04941fd92411991496612191150b8e3432920c09320ba49627dbc0851f6d4876146921ca3730b749414fb784c2090c0118fb700fa30148dc8be09f6f098411c824300464adc1e88755256601f43808a7f14fa016c08b813d024a479c7db8c0d17e60b04049847302260d0c2ec8c17075e3f047b780e92482396295bc4f921514ad632286410ac94ace03e92b18b8e3052907d213241d4abe16b82db03d948761488316a3cf0a2416550a980fa3012820d1e700e133f61438cfca013253c2c489489e77386432a862709493c5616b90a89bcb0a2477c4d7185123cea67ec263059532de36f903a94731d348204243848600bc804921d204228e4596c22d241928e6121802f243a01bc0b78f1507fe487c2c08b2d07660b3c1d988ef0f62190494784d314712cbe017902124192cb6121802f243a01bc0b4815d201244540ba85d9004635c459785c707a22cb46f28cfd0e96455c2358e0524323f4465b52ad87663eba804c24304724874017806f1f5e06840234b2f8b8e2cba51cc5ed0bee190c51c48ef85b20b6c12846bda012441c47785ef0d79487614382428bfb00bc90f9115082a48ac810921d07c60a2c2fe8e06a5570a1c165459189f216426b8c4f909e235c24f9c43513e54aa63a8870f015d4a9e319908ea54b08bc7e943e5806a0f927e5cfcb20154a8e0df826323114a867a78f58a38b08b40df82e5050a3f02121c07d04854556239915524ba471294fc46709052a7627c84f10019090e54e82430bae176462e4a9f848204424dec263049d090e03e8242936b05347b645b58b9e308a121c26104862a7401189b50bb22fc2121c261048512d67a78f92848726f425a80ed0472011c00880151fa6053405f80c120ae0cac11b82cf03723edc12184cf091a124c20e8406896b26f411c8fd3153d108611c80ed008e00cc00a80111ed6030405f906508760b5c81d85fb0c0a108489a8511059e06e40d7856323c2135425a85b5080d2a7e07680470056008c62483cf1c5210bc60e49bd847203b40238031006600447e98a9d004626f40a680c108560f3c3aa870100b603b40a680bf05ae04942ec814d153e300c077816b1df526f60158023137a31263a587550eae1c0402d8125027a2fec62190e3209631224dec0ed0472008c1e889bd09da0b5c8708f4f15454a7609b813d17d14a6e2768f9ea533105c71a528f8c82190c377528b9dae381a103cf6f040d2a7603e928b153a0ecc947825304be0b3460f82890b9a308a947d28b0046160454e88e307a21d54380805b0bae0ecc09e813718962fac2698af4a5170ecc551525d806a0faa92dcbeb242e312a910d22103713e961468fa49cf33dc473c522181a206d254ec07d215e48841d9823905a2094c7d780231c52171c3aa8a9b153a1c0402d8117050a0a0c70381b9027a134c6275221891e42bc2e38c22a15f0ecc81fc2391f6d406681981149cdf0fcc26149d58046473c09e89d495eb03b47374aef9c0e3f02551c2631f2523b614886ad0b75123e1d9848e8f4f145471a448f845e123a3a4c20b040d123e13182d0856700ec1f040b180461274251842b022e4882004c009091e02c48a08009203202c4159929719250ace7ee82b3001240646d3802f1e161d241f485cd1b411d260049019056605d490c802f1e16123c5798af5252a0faa247c2b3203200240ba90af251e366c07180eb192649d490d84491b110ace80c8009207e02c2004d01901620024159928b005e3c1c01189b5091d0ace05882611fba02c480c800900460acc3aa870100b604dc247c5c719290ace15990af01d600bc07981c70012) (ReplayFast.packedGroup 6 0x342620a802f21224832683c287206931fe1e583f5080616848f6859e89cb13948494ac987d6378c02744e59592094c63f8d07241e08b49078225046a00bc1fd8ed709ca0a3c91a806e9a0f2b24129823925552b2614390911a0e484c88a920f07d62b22683d09318ff10540178287212201bc1f58ed498d72e145ae8bcf145a2ef2621c5dd17b92c7e5e58b5920fe2e0255cd169009d2ace08d8b808b6b00bc1478ab300dd164e093912a83af3fd427a81d68a771a143468593235103ee07d85b52432484c0e9853a950705bc90d45b581f61e645698ab915062c7c62180fb02ea096c2da4c438046016c60f8eb0963f04dc6214a838a762a0c07d8239157200bc023802f21260a1c03792ad0346066c77e8f7b0c0217bc21f4ab98a764244541cf9107d52746017806f03420b3a4e7c3b309a606e24e6c125027a31aa4d8d1e9212d13961fd900323b218ac28785f909ca40bc18b45fda3f246442ce4393938e011a0e9c23907d503ee29d802f222a424c14383f307fe01bc7c781d304a617f40e181c513a208d411c804501f626c4042828704a609341c98f8f15a6273455c8b1f139d03ee017828721260ffc03781d304a617f40e189d1046a44545418085050e094c126833f02ba3e3c4e680fb0b9a343207dcff50e96381468380fb0b9a31fa683c5cd1991273647789cd1ebd2c7e86685a281f7023c07d4a83850e424c1ff81d313a208e47c78a829573096c68449d184a60b2a0e9d09307fe0a1c7c7802f00de0fcc29d8ad313a2084c11a82250472011408481bb038a074c4d89045010a3eda4d8c50f0c6618c47ab41d3850e0ffc4778f8f1362074c55c808518e12ae60ae8419010a2ae46838f5f1e0a32e24d8c419010a057463d8d371e0a26c24e8c02f008e2b4c8498f910a760fac84890d5005e0a1c03783ff11de034408481c313a203c418b8ab3871a0b3a4e8c2871d6914ee143802f13a2487c29d8f31044a08d4037816f1cfe05a403983ff04a63d1c12645fda1260a1c75d453ba40e27442fe802f1e1605d4569911521260a1c1ff806f11de05740b48f311c86455c29d8b1f15663c1455449d1850e27424e9c0e9009127469038ad3222a274c4e8802f00e60ffc84488ef1f1602144e649d393a6408490391151e622b26721853a93a7481c569911513a3021469d89cf8b9a34fa4e6c25b157126c65658ac91ebe331229dc02f00e610641ff9089222a099c90488ef1f1626c44e790070bda17e432089d30a1e27442d989cd0a762c9286ac085159d3ede69d81d31a153e2e017806f04ce48241c991249cff17dc73f4efd87fa0fcc7bd8efd09453ade8ec80709d6b00bc03782cf1bc7034419a80f49297252c29f894c98bb04f40988c0c886f10dc04a80c0884301f421049b5824a04f4679442195a610841b885370046378c37e874f079e26d42178c4c936b2b4c1b88537004610846f186fd0e9e0f44471822d079e10ac0428c13136a31726f1ca99152e016c0428117026e04f40928c1317da31348aa8bfe98bb4a5c5f64c49a1aa044a60fc433085e32a2210c07d08412a4e7c98a7b845a06fc7c592a288431084129837115a6008c12d8c21037e4414951822d18be13b40f683d10c661d2c84787571eb200ac01a8f95188908861158221062d108603e84208b6b358c6b48de3239d10861b885370f422b4c12d8c2086e301f42da842106e22a54549925b14f602146088c1f07662f7c12d8ff70019307e2da842106e2496c1298f9304b6307a5efcc5b0b9e31721b8c07d14f610241b8473f845a4af21b8c5b508422fac09b8a7b23d64a5c3a9825304b61cfc006822d1f260e741b84a7b8b6a2b4c03e8c5894f3096c90b45b580fa31242108a790b6a47bc5ef85b504a63adc53d4bdfa42e021460645b58472008c5ef91eb0eaa1c047db82531d6e16d25efc02317d210bc94e83cf0ea21d5471687010916016c2da867504a63e2253ccc490842008c81491c509da0f443aa870114f247bc09b805b14f7096c9634a798842312401191c509da0f443aa8701205208e453c928d0b6b094c16891e70766096c2da8c2494f3140c27e802314f229ec75a8f5d00b6045c0928bdf22a6407c1338283050a08dc18b51ef810a2f82863c00720953ade117850524663e2275ac40904b62f8c28290449893108403e8ad317da2b4c62480851825312694b8ad30472094c16883b318c2173c8f38c5e988704f46544bfda1e63faa210c07d08412a062ce859f1ff20b441658571231e37c42b149b78c461a4a210ca81084226dc6218c4b00460214608813d00b61bf43a783d1079e13b421582671f4e2ff42ce8675218d310e2108a81136e310c54a8a93004603b40a68493035e497457a815d045a08d4267905718a602340498bfd024a11ac02d8eb501f9310e0428c1093ab099c2d049b79d6e26dc04289d5181926de75b82391fa6008c0768047005626dc2768c4307a126de11c80ed008e00ac75b8fd30046310c1e7842b136d310e0118c48936f08e487080ed008e00ac75b8fd300463db44db91b9022e4af402d82710df61bf48bf87570e9e158c1e78515085e0f6c6214eb78472008c95291c509da13f428183d10eaa1c0402d8117010a3adc53f8a7d024a10dc5f9860b012640f275bc1170812021453f8a7d024a3d745f984a5210a3bec75b868b0b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x10ea2b8c571141a1b2452345718da21b1450840d381a2034c03841338ae213aa097c073072e01c2095c12b242a2e02095c12f178604ac653412f825e04cc5ac4a4f83de0cb49358f6f012d28ee204868b21f127d62188c9e93c3109406c809a89cb189c32a430784c628ea16dc30705b601f427289e1152d139652f82db0046021c3c0803715e600bc0ba84e5155a27945668ad705661bf43a789f51dee0574576926d15fd27d601783fb1dad279616c8f4285b70c1c4f28a4f006e296c16d85d314e127961838a6d00ce278652a8292860f297c3c08b090106397c54486030bea0c1c18282fb0c120c2416c82d708822aa45538af3162a2a9421a8ae10d2e0b844fa89e10cf20d3c59583b313c92c265548b0898d7023c1708121086a3ffc8054b0994be2a5c86180089513394c0a58c6a94bf2c245448ae5010e2aa452f4a8984e600dc52f807d151131ae2fa860905ae0b7421d80c4959311e416c82dd15912ede20b8f2496cf09c4117850503e92cbe21f849c963f103472d4b038ade102485e4aff81da46e256dc03700112b460a0805e959b094c52b4ac982da0452272c2d905ba139216dc2db05b2410a560c04100392afe23684a494af0b6c16c91188f032afc3c08089010e295a55fc781054602240418abf14fa2aa40044abb8b2e1442557c307060a0b6c16c8249049e15ec1504aa98aea0b6c16c826d049d1e065578aa901021e0403e8a5704e62b3416d85c71f9a2b42557c0370f012aa63c08a7d010a293c1398a9705b6171c7e68a9a954b09bc51d40f1804a03c2542c2db05b23792530c2711475295616d82d904ce446251dc22d255d274e20490708f330f1c16d82dd1f911e0655d8781010a1e6452d49d187ee04523cccae5204e00223c0ca8501022aea3bdc503208d1c5637886ed0c9e1abc18b45b58a0628ea07fc46b1ff603fa17ed2a9079d03ee197924e812304ec33e848a806f00dc3cc8037005e0a1c93040378122445401b8b0f006e024407d8037012216d456d82fd0b9a2c1a17ec091047248645528175160648ac57f83c5005e0a1c848806f161605a417e8aae8b6b00dc0488ac1010a03ee8618a60806f024488a80fb161a00dc07d8091222a3e446d844198ef641fa12fc46b20463f420afc4191d8d00de07d8091222a057c650803704be445404880851a51057e88a809101f6057c12fd0c31761057e88a809101f6356c1ea80851a5216d412f8dc72122057a2dad1150122021469481751b7a00bc143806f02ba05a47828ce881f703ec0178ed70ad70fec84944e582d201c41fe811485fb00942b5825f225903ee86180fa830f099c90440fb81f600dc0c342b3824a0a3a01bc037242600bc90f92191efe1ec411a9017252500de20c803721920bf484a428f8042457a0c3c2b301f60a3c04881870b9a13945d6428f81f600bc049828f00e601bc1fd905d21310ace07d802f050e01bc08481c32132061c2e680910566139611c85b4830f00bc1478073083201bc9099125030e0fac11c91e8851f484c017828b051e26c411c87b107d6274a0afc02f050e455c90640fb82be03ec1439157165d05ee2d483d682bf430c048815f1716057c0bd828720421c520bdc15f02f603ec2e68253050e00bc0398419179601bc5c084e5089208d41128f5f16da2c7c3bdd23b0e331c643c0415f8ef602440af477b84b605ea38ac02f00e610645db8b7b16aa01bc072877b046a08947af8b67011e41fc38a870d01491dee0178eb5008d05ee7c880fb012205ec3adc5cd175905ee07d8287005e01bc0ae8073083202440428c751a463c1465e817b02f21ec456482ce8e270ffc1f9904e89cb011c6f182c68567021469241d59062073441d40fba18603ea052c025025a0b8405241d381aa115207dc5c701f5057e0428d0081f700bc11c80fb008e00bc90f89d11c0d03ee04890911a4e02145d740f185c20752048c2b30122422490983eb2572024686180fb222a03c45388a73056600bc143806f02be445407d80f1005e13945ec828700e610641fd806f14e229cc15985d717aa08e42da89b1012241720afd0171efd03c607882b32432484c01781d31e1503c62e38d0909ca03ec75880290b8e0acc11c8f4b01e2038c8f484e5242603ec0178a6d14de2e0c5dd90c91ef22f341fd84490ed210bc5e280fd24822dba07ec44902be48ec235811b0ef21dec389875b218e03f2159caa918d6295488a80fb09ca2f64721911514aa03ec5388a731552422c01782b3243e3aec7034aa99552295407d911521862e5252ad0c314a93aee116908b13a30a2c4e84eb18b8e2e4a635ce4707e63bdc1378fe3211603441168df505a12aa68618c6a954f2aa4553831698d703ec88a8a5516ba31ac88a80fb02ea2f3c2728bd9005e38a43a58e05050e01bc0ae816916e211ac8944c6ba22a03ec52a84e517b231ac721c5d717a931ae88a80fb05672e145ae802f01ca029c93a8b71088a3cdc635841507d20aca52ac5c714aa342627280fb1a1129562e38a5509ca03ec2e78bdb050e4ab2684c5cd17a5295652a84192125295627280fb14aa171c5ad4a5581f613947c88a550b8e2f3252ac5c7170628b45dd44e589ca09cc07d911514aa34245398a712361342652a8239223a0fac07d8273050e15d44778f8b0b9a29aa52acd092125294e52a8a53062d) (ReplayFast.packedGroup 6 0x18cc8c44fc3a10247e2101c2d70f6107fe10181fe9f6f46bc826904a9ec3119c8174f4588d23f0c3c24f3781da437a758c04f1f9e3d847584f0388ce10d4805874b0ea2468c7168585090539362ba826b1e8606fc2cf85a10a1214045fe866b1e3e182c23d84069c4b194471d86230b3536d620d802f053e0124025812f01a645ba6d5c22d24b936a614491a49b4b19ac87e86909b3f07947c841ff83fe00726cbc6110a8a192a1c2c5b10d8a0e1432587af0d4936361348f4507f201826c1c023027a416a6b0c2010541354e2918c329a3b171c2eb8c330a4630ba13dce4d04f5340620d8e2499c70fe48744c97866e3cea2b9c4990d2913f627e85730d0e140c2ce44fd8b3e168428184fd257513ce27c84f31b6931ae1f88ff11c5105fe0bf85931a7530d62178f3509152e9e71485910ea20fb478145918052164257ec5ef0bfe144257dc6050be210ea4d5d107059d26a62a089aa8d33152c29f85451351164e2c98d0b09ea349a2c9c4f109e63402246c5551d5110de2d38df0819f1e4c3da403b9b0610dc01d8d9f019e325c2468c35234e002467185931b2e31ac82345939b4a10da246c437019e325c84480811a3a10dc01d8d9f019e325c871814b19c631ac7df8d52886f2e9c01d8d9f010a3fec68e403b819e325c21b8d1d0076052c34c8d8d00c636a401a8f0b07d23cda01dc03b20be30d221bc03b010230d201dc4371b2e1a646c6803b174e421c68e80cf192e105477b907f02ba045c0a28d830ece338a01dc6991b1a105401d84371b2e119c04280711a3a05a46c18ce3085e008c2c9443981da00d41f48048886f36945d38d83086e00247f44437819e325c34c8d8d1b5634746d28ba715f62bf47f48409029a03b421b8035078e486420a9021025e01c410090011ac20ccc0638af50872123483e4daba02e36960678fb68d33360c34c8dab1b4a2e9c0678c972116365c8488c35010234740a580630b8e36a2848c0cf192e36945d3907f0012051472b8ce318d6354a845c0cf192e36947298ba68d3336945d380cf192e1a6423390899ca6365a34cc6990ef2422468e8081186a3b8c0ae91baa1131d646d28ba7210e0fc461a4699819e325c6d28ba71b06422468e814b0e9a1a62844cda521122e9a34cc06300ba36a47148698a113033c64b8e531b2e1dbc86b90271b5141fe031907ea10f033c64b8b1f20ff00246c14da59b4a3fa2811c38d076d36961ea84a9019e325c57d8afd204600bc7ee80ed243236ac2e68da51fc24a5282ecf25248d3f6e826901a8e333f6c38c91d2a047021468e40cf819e360a34cc2691aa5033e34c90231a3a033c6cb80a7215a338a34cc0cf1b2e009c57d8afd20ba338c239814322a641fc61a8175005e1a6491481691b3e106c20a806f1b5636341c88433089217343b48da501c649e283fc0cf1b2e397c82fc07d174d417604780cf1b2e397c5d3811f004e10cc8f5874b0ea21d5403e8e050e1e1c0461a80ad00b605d46cf846b06a23e5a823ce571aa5033e0678d9f2087119c7fec435004e04ec89540cf819e04ec7fe40cf9a3a402c3a88e2d010230d406790a119c53ff680587511c5a410c21a8ffd0916103433e8da8a0872e9c02b90231ff6367c2338ba7205f04e421a80272255408e68e9017810a2e9a7fed1eb090a1d446718e2d15a22e9c09c91af00fa367c0ba8c349ff705d47f4c07d186931ae6358c35010201f45d38d831a3a11a40948fdf192e396c2068da91c5219f478187509fbf04a4014900b086a3ff2635cc6b1a3a04746c18fd188d23f260148fb898d711a46c18009005231ac5d381271f7310bc8954c6b80522c7c6358c969f6f394c64b4fa983f20aa410e4f91865a46424fdc20113f53e2e16b832d062d3e1e1c681a503153dfe0f2917e93bf0dac1ac89de93c70d2c1b2835d13c52b862048ae09ebf176c9294f478bb6495a79bc5db24a906060ce8180826714040994f318126428a18fc621063d26f60df89bc9ae705dc6b94f258062498a782c2711f113bf6194919481b303648434767885e11a484e912b0ece1db276fc16508d62a5a76ac1411f793b1e0a58fbc9d7714542228eb58d563f7c20b8fb89d63013c7e7905703ca02fa721c2331fa51dee72b8ada8a5300bc0b7927a838313f43bd4133838214a40994e3182963f8a6dec41b1b790ffe1ff859a9bcb00cc0188e589bc7094c8ea433f867e3d0a6decf070af60a740098015080e01d40858ef89b6306fc5fe4d6185ae0cb47694d09827238c47d44ca787ee0fcc8908d6107b12e461448bce96131d2c3ab83d8877f2c2403d83be965700440254b1584c24502584c433085e2d5a526c38b072e06da509c6d11425285636286c90d862852509c6cf149927ee1cb91f493d327a4509835d13f527a61b2836b13d12bfe5c884f109ea2e4a576c40d15a12b7e22491cf15be474a570c68b20bd2b3601a83e3238e012a4afc16d12bd2ab62048ede89d308242748530954f06fc9324aa5806e0dc254bc4491fd20f62536d29108a9297e2a58f8294b703541ef90870a62010c104801c94ab0cdc3128a478dca1952508c1ad138e0eec1c582ca863f0c7c05082e2817710f40498af70bf628447248f6f148e02ec074831724d606f40f8801d0c623c7a523c43d012617ec5088e4920ca3c7c7c345fb8bda17ea508c6090bea)) (q (ReplayFast.packedGroup 6 0x34c254ac32f1f39292e19782ed045a0cbc76482ed0492292c95a8acb006e3f8c54a807914d5292e19782d7075241ec1774a0580d62d0a4d4c135023633c24c6cfe31319092629b90f1049126367a481131352246e1fe922c9227253c49d8359123514ae295856f08261c1c2df49119226152c29f89109227244c2a08970930b0e3452548eb894a1372214c4290ce6182a383c643071e3c5229ec32f05de17b416b85c11cb206f47e74249931a0924383853d130a0b2c0f5832f0d32077c4cb8a05041e2b148d588eb05dd2b162a5882691d714f417485f304921c1c4c282cb03d6265c34c919d144606b4527854b11d52816322853d0a6e0cbc78a83a7008603d44c7c0b3250a46ac1e38530930b1c1c124810b05822a3c34c86331d92152c29f8911130a0d5c4c747078492281454787070d312a3e1c58645041a3c52383c53d140a092429b832f05ae18cc17780b3151e1c1c0218ac50a8220ac8404ac591a64202547c645243a38f2502c53d021625f4502906c949726a40c14a25871a0e9c8cf8f48940b09244c6853d03be07ac466896b132e28944c6810b140a3a6c1ad8a4a9493069c8c642498a7a042c124498d8a7a042c4c6824985860b140ed8248945314e42a28a28944b010c8d5438589da15141c24a23865e03d2503c07d1407021460449cd96f2020459d49ad970626460408b44931b4a6c29e497d816e37d24b4c96912fa2d2c0948b5692fb048474e4969826e2732480c32f05ae0bbc2f689011c0d24164848549129924060de91888dd70bbc2f9809a8bfb04f409b8c988b2704ec2e78b5c8a7b0cbc17685f10bda45a405b919322fe47e429b810b12023c541c6838f074e1bac12985930a7a36a4297453d8a7a17f4501835712d117f62fe8543131a0d5c48745fd940a0d5c4b54593865e0bb42f89169016e45fc8fc8537120a17f402285931297289429f8a228b27164c29c894b032225f2375c32f22fe47e44c882c5008a1baa482cdef120a14c24c8c38f065e0bb42f8917f23f214dc34c85310a5e24162098d7092030cbc8b480b322fe47e4085890103fe042434c453d8a7a0d641b789050a92250229ec53d06ae24542a489728a7b281c29e899093533124086491f92da24fc1ac891e8213082408449018036100c48082c304a1240634c820d080615fe00d8250870b20ac2a388cc82170cbc1c4810b22d20bb405b85ed0bde3c5488181c30afe0e1429b8901050626a41fd801507ea10042018e61049617040d082c5007208440c58bb71e5526a60e1832f05ae2a3a34cc699135a26a45244901a2d20cbc48043858712042c8b4832f05da17b478a81c30afe0e14480c0ed076915fe19782d7078e00fc8d5438587120cbc08582ed0bda3c542f781c3050640d488185f322d202dc8c9917f233a0b5c4e08ac50952438c77a8479138e08947b78fbd23560fd4201817d0afe12945db890109022b1c45686dd070924064808ba902623482563c481114d2b1678a81c3016e0b5c89a80b7065e0b5c7b780372356062c2008e608213083c8d54039838600e40844a91826a257612e867d174d24062108bc51097171c5e34717968602045c046718b8e375a1c2c60f0ce2116441088b3070a212a338c8bf109a208c1c2c329070915fe4588247917a116446c417d8fd61fa422c87f082170cbc1c48717076a06fc131810b1cfe0a0c2bf410b865e0e2438b83b5120219c44ae81e9021633f40c5410b87121c5c4e38a9102161b8c3218645065e06fc1da89010ce2098c7e7895d03d2440c882817d099a3f8c5338247158a010c8d583f50fba1fd43f787f30b4216342d68b28958b190432285650e0e29ac03e8a9495332c4c5358ac71645091e12382ca95230cbc1c48717076a06fc1318fcf05d20b5c78f8a8f9ede46aa085c3890e2e0cbc1da89011fc646741c48717065e0ed4480867102162a3c0df82631f9e299c5488d0703163bb41fd91ab128f010c4a34a91a33a0e2438b832f076a2404338810b151e190c32081bf04c63f3c17489c70d2e1b9a547cf7b19c63bb47c782870315257695183b492033b2431992a28ce3240419783890e2e0ed40df826305063f3c2bf86712205240619783890e2e0ed44e38f151cfe17b488182ef1d923bec730826307ee101423c8e6d21de0a1c5338a910dc648bc4ae8a8f14b229945288a6f02c219f44804a8f95322b1403c8a8e95332a6403c8ac7159d2a6654c8ac784c219f44904a91a1de299c321864711f62572533ca6714b204d45324a67827a04c4562495d958e299c03c8a908ce30c4c17482d71cc21004338847b12ba46ac30581eb041e15f238bc0ed0e2d257620084052356082c73648fb91f625742558966851700e4145806e9e8319ac8814e67973a020c59f471783420e2419782ef0bda3c5438b82411e82069c1318fbf1cce405e80b8087228d405e5cc900180fa309a7fdc5db0b8e36027a0c03900dd399e8ce832f05de17bc2f685f305ae0e240d681a1034e1c5c1318f41048207947df91031e2a18a474d81bf01c60b7c7b7804b0422293c0378fe90dce401c23c810f011a268c15d8eaf0866009c0558e6723d53fa61088e410a564832527c3df08a51c5e1c4832f05de17bc2f691030c6606fc16b87170032293a38bc1a1034e0cbc17783890bda3c542f791030e2e043a7e7c32f05de) (ReplayFast.packedGroup 6 0x2612101c4dd075209fc1fa832f0aca010c0d680f501663f0c02283f30a7a0b2c1018a8f0c8e43848be453d89ba09fc1fa832f0aca010c0d680f5016646ac08582d703be0bb42f6828b1cb1137613f83f5065e15940d680f5006e01141fc83f3049213747298a110ed619a42fe44db86b2247213fc32f0a7a0bb42f6817d0166159408582d704fe3964021828b8506070c8b0825084ff1704197853d05da17cc8ce919322fe054c02f812b0aca092413f828b00ce24043958749074e01144b88fd31382250426d8abf09b925c66e28aa517ad1d263a4817c928323ec2628bd106e236fa480c17d071e1d2607689c68e571b2c563428b84fe15942e0832f0a7a0bb42f885f30bda47e48c9815300be04ac12482d705161c1c78a83a7006e01142fe872b1fa6478456284db1382105c941840509950a2e2e0830b0516271c0d6872b0d962592395cc4106e22d2213fc5c1065e14f417685ed232645fc8fc817d02a604ac151810b0fe2250447f896b12e61d241bf893300d61cac13f81f702120a042d7897084ff04ac0a9817d0a7a45fc19791f912d6464c4b9872b0b8223fc035810b12820dfc151870712ea16c413f472b8fe21cac397878b0f6e1a8c765897112ea0424383474981660b041c582028a7b0cbc8ce812b02a605f417487490aca010c29e47498fd245e43f584590fe2291c3f6453d837e46aa0bec47d065e0bbc2f9809b0c6618a42f6856502a645a4095919d05ae011402180f5074e240470382c103be39a4527817d0039054e23e81a7016e05540a991690816391a23ec565021611f402287491d9202dc319916904de391c29e903913a11d2602f8fe307ee3bac8b4447d821611f405980b7233e068401b898488fb0cbc23e80f48cd3020427f45fd806e2d0c2c9caa5187513fe608807d170111f619782ef0c6617bc2f985ed1d3645a4095810b05ae06b41d381a1034e0ecc88d82211e5a1ae42c98deb04a623ec5628dd517a232c490b8dbe82570924085832f05ae045c23e84ff0e922634334916905de14f42fe812b0bda18cc1d382210b2519a63a48117021602cc8cf9085022606841fb8668931b11f47dd474988fa045c02e84ff04922acc0d680ed1275080e1978f1504061d24165494d96da04a45e1493b822e03ec4b4491b8262049465e4913968e02045c245fd865e292a2c9d19f021a40e48b444ff8472045c2b2810b065e164c31991f903c6156428282ef09fe0c3c2fb86430bfa244c34b86e70b82271c8cf8fe3123624ec12189b4927704f4580491b86260c3c532812914a5244e19782390b2647e40f1863305de13fc2fe80b3022e15948ce891300864202489c3f50802127a2fec30f022e15948ce81ad0086271c7f191ab0dc6299c1fa8401094913fe19782390b2618cc17791f909fe078c23e8117233a0b5c2fe8f5d05960e2c78a820b23560fd478f849f094a1a0c50845fd865e08e42c9863305de47e4059847d022e042c19782d705960e2c78a80ed1319164e23e82d721c2164c2b1917f03de40ec0de8e588b272c8c23ec11708fa06b42fe859301da03ea2fecfe301da45a22c9c10b04920b0423e83a703420ecc2c980ed12d1164e08b911b0222467c79683fd07ee1014336916900ea017c2df82710bfa164c09d8bc90bb22f122c9cb570b262d7a2fec3710bf911f608b810b065e11f41fb8913022602cc07a4913922609947a4491388fa0fe41fa83f30492102c559876b858a159419782d7008603d47e991ab0166077c7e182ed22fe43842f8856303864a0c29a447d822e467423e876b00be3d24252840108fa1dac16281170aca09248ce832f05ae1284236804301ea017c8d580b31566077c7e190e122fe136c48d85628ed7045c8ce923d0cd30cbc07a811702160cbc16b80b300be2894533876b1e2911f608b810b065e18bc8c88e9b04e202cc3349085022611f434b4669822e0cbc8c88fe303be244c13881eb1d3618bc1628249233a0b5c5598f4921c2127c67184010cd23d7434884eb1237042472c49139d36159402186e3235617044e383fb080245e41c784cb09b52426092813d19e11dae8cf81130342246c4c2467f87f238da2b2c249021646742b2860d0c5e18a43198a9922d202dc50290851ca62c4c33f82c5122519fe23f8909129a24ec4a790091dfa1b2c32f876b0cfd2c4e25081ad156608e42b34a058aca2a648b480b70bda0b5c89a8b13153245a405b80b30aca18cc314862f0bda092408582d7140a0ea45584a05938e2ca4162856704ca271c1c78a25158a28146e24b2980ba28944894b13953245a42b285ed05ae06b455883a909b9281601b8985233e2acc558838b14092ac63d8907a9533382c197810b0aca17b417480f5074e3c541058b28949703ec0d680f48acb0cbc176810b1e860cbc1768a4b05de0ecc81d856502163b240d0919f1fc60e9c059824916961a545db82c10586312478a8b13156229ac0938a98989306f410581ef250a142a5dbc32f05da042c5944b4b865e0bb4525810b1d9206b48ce8ce31379159611785670aca07ac5914b2984c641b2502c037124e23d45528a0496472a3c1654ab396462acc5b64b23824a04c46624a958c82190c3734a4b9496271c19782ed152a4aca565c6790cee36da563c9730d8a25da562c9650d86259a2bbc5770b7d26a64d48cc50252))) (q (q (ReplayFast.packedGroup 6 0x17c429785310a5638e2059c0fb021a018c33f80cf132e244419780b301ea074e0d685648167074c0678537021a1704101830f04921c1c085919d00860ba416b80b3250a006c274851314b60f742bb41d381f60434031867f019e0cbc8c88e9b049218bc0b181d30a6e076c0208045131e10a20e9c24901f60434031867f019e18bc19791911d36058c4cb89110a6e010c0df898e82c714dc0f489111d0e1384297852b1d11033e19780cf0c5e058c370865482c704ac06781d3021a018c33f80fb04060e3418782490e0e042c16b81631db61afc1979191233a33e41b9872b0466077a155c5b12215077e49e866712cd058e09580cf02c63a6a0e9c1ad0dc60eea0b1c0ed0775033e067870702c604ac0e980ed0dce0eea0e9c10d00c619fc0b180fb04060924383812b065e03d41d58460819f058c19780cf021a018c33f80fb04060c3c383810b233a18a48bf82ef03be251c0594163865e033c85c810d00c619fc07d8203071a0dcc12487070256042c8ce81ad07761afc37284db02c624a44798937126624bc30e82ab120646643cd8ebf0c7643fc25484ab0b4e16b449589311bd6074c30283df0ace14ba155c045124d058e197919d06e642e426d82ab127e23f44b7895712d618640b1890f008a25220b1c65f05aa18e40fc832923321e6c39e8ebf0e6e18ec0b1834085570cbc8ce83732172136c30b858f12ea1dac48b81f9065246641558e968ed701144a8458f8b1216c476587b50f260ac42f244db928625dc49a895b12da25cc331861d0b621a843d9879f23322454022894e819f0434031867f01f60924383812b0216238c276876b11e2136c0d683bb0b3a1afc06789210b1623d2067c0cf0b1e23d68368100819f248c2d88ecb0b12033c2f248f1821603ec08680630cfe0924158876a91c70434031867f01f60924085832f123e41b48fc476b924a24d41ac89188c33184c30c89728cff069c8c5406392fa018c2058e530ed5199e3318967125a25544b1890d0c2616c493e84cb8a964662031c06304920cbc8c8862f23ca41cc34b86671e31018e07d82490e0e04ac03183bb035a069c230c9652076259c49689630d820ac401d4063821a170407d8203071a0c3c124812b05ae3b6c3a4867f2246018c3ec919d11ee0cbc47a804512020bb48bf872b0be623fc7e98459138223e2031c10d05ae080c1878edb0e920924891919d01f604ac0318461125224d42658083010213742178d0e8997238c21788f109b9118638380fb021a0b5c101830f1db61d2433f8063021604ac124838d0b82448c8ce805f00ba0fcc1fa83f707f2094c2658213008201140f2801d037601ac4a788e3128a118421788f1811230aa230cc0508c2304a265c74922464674197826904a20bb48bf8e0d0be61cac03583e91382132c26b88fb13460aa461648e3987a19f461b44db927a136c4b2467f8a6e0cbc08682d704060c3c76d874901f60e34124812b224643c448291f9047a19fc1f5806311c624bc47e890f055201ac68e8c3091c714dc471891d0a92240c03588f0923b23fc0358932920b0b5c101830f1db609a4086874900b92406021801d03be01723b5cf2122d11d2605b8154821b080c1c6810b065e04342028a4902211cae395808301123042086c32f14920432395cd17010230ba375cd150106303a33fc905129115964b189610a922432086c2490216080c1c6919f1dc245a207dc203071a042c197811701f606b4086919f01e910a6514894a821b467407d812b035a0eec371811708520fe4197810b0492017c0864429865e4674085812b049203ec0d683bb0dc6043408b84291f7642e42b291310e911596206859a88530cbc8ce810b0256092407d81ad07761b8c0868fbb065e4674085812b0e0e092407d81ad07761b8c08691c10aca19fc2df84288cff045c7e24565865e42e48ce810b02561c1c07d81ad07761b8c3728203061e077c0f2872b008602cc07a44298dd6094c16f8251037610a408d81291a26172469a44298aca10a409a8cb88acb13e4710410d822e3d2433f810d049a3b8413b410da02242e420485a081f7045c101838d0492042c8ce832f01f604348cf85651e9212846718ee123211d263a481350252331a3a4cd33023633ca214cd050236333a059c2e901660b5c8d592850802100c8bc84288dd71bac690811b19c91bae09a8129197915960858203071a045c086919f025603ec18782490e0e46741978e5300be01741f983f507f242e403a85652322367c0ef85bf0dd646aa395c9970ace26a2375d18f008600d44cb8f55135115962b286eb02522fcc0418cba8dd706444bf84811301159626e819112f60d6c4c044dd9a26020c606410d944603ee101838d049204ac08580ed022e03ec086805f07e60fdc03a811109ba14f40418f508a7b32340908cd889bb3d44041813b0252319a086c117127604340888017080a094223ecc8d026e2e72145c13d02522d8a13fc3f307ee131a101c12b065e080a124c12b065e0e2c101c3b51e2a17b40bec0ed05dd054e1c5820b1e2904ae2b2804304fe0fe4085832f0a7a054c7de817d0216054c23e85c1065e09fc1f9856505ae17b47bc84dd040618bc2f983f70256092402286eb1bd60a2c3838e59158a2502375c4c3098e114c1c790788b830cbc05986ea8a7b26f417644dd8342) (ReplayFast.packedGroup 6 0xfd41e4826d09f9033e00a804a813f027c0678c0704d2021c59a40cf84e209bc1b78b34813f033c0a89269166a027c47082d1180d027e2768c0900460f443aa8701003207a41168c0704ae20dc418805b008a045c3df80bf013e2f82470c257056e204a067c151019e2cd41349268819f2384478840307ea006c0678271209207ca478c8e114fa29fc4788271019f301c06783a1182d23c61fa83c920b1033e53f8a7d06fe09ac06748e180c60dbe2108c0882a30544609836f0a76301c0a885798bb6304a29dc8e118110dbe0a88c1307ea23d441a415187ea0fec53f8a7d02a220d41b78c0704aa3934602436f82a2100c1fa85a102a2100c1fa83cb00360f2453f8a7d06de30442cf850321e6182a1b7c15100363da429b83c718160f2c1b78c1482a305441338c0682a314ec0a885d318290dbe296836e8a7710041fa83c907f629fc53e853b181a15e444288e38c5a10ea2bcc42f1811054653f8a7d02a215e4343c5e1182115e620183f50b3610041e583c907f6140c30585790d4e136e120867286ff1a043438f1e86df145c446415191c623c40a8836f182e0eec33b8c1306fe09ac602437f980e0e841aa887106da1f9433c8c0d05c22f840a38dfb0d86224a1b7c151182e23c460383a10776238c33b8c1310ba09ac8bf83598d96223a0a8cc1711e2301c1d083bb11c619e4606883504ae0dbc1b58359166a1f9442e88710292054426d8dfb06fe223a478cc1711c619dc609840307ea2752471cc0911c623c44708267182523c61fa884111e2304c47ac26111e7018459a48f188060fd42d048e3982e301c1dd83a1112123865698265166912ee31782ee8913023c234843520161d2c3a88e050e1e38b42444451897611423f3c0b722d11df61c6818a8ed713a470f4109845a0424706804f03da18cc764475d84721cf613291e68e6f1a5433e8a368e4f099c168470784ce1c4c71346c197fa168233fc6db0d6d199e75e8c068cbf020c60946559f321c447d1461981be3c92304ca7f24562b0a2f9c4ed202117063048cc70be632ec81385c08c13160465e85f3197600240418bf28be700dc5f985f30c32331411c8fd3197e32f401b8bf30c1232e41398cc71c521d2c3ab84a70a2a171c66483f12532330a30cc03717e601f45b082730bae331a304c03717e618242f940f59c2203d2304ce470816330465e8273198e3f8c08b826f045a19f461a84ed0c0f3ce40fa87491eb118163ac8a39254517ce03e8b608b83021c5b04567885e43143a88e2d0ace021c68a858f827a3fca2bbc00900c5159e2178565010e32ec85080628acb008c0938469225514f615d82bd120d14be19b86528a570e5c7eb451d872e499a270c6272369136e314918285e318a419882f081bf037c88f44a1883e2382248c3ed085e120a0bdc44907da05ec3be85ab095905ee224875d02f511f623e80330062494223ec049009608a47034429892a10ea183c3070b8e0b6a183c30703a62a14586430785b6074c542842903a61e041838ac904862b8c55a8a711512397c5558fdf162d10a60e980370f0210a45868a9b16420b6c029824314e21e645448e5f16222aac7818b1688c33fc41f84429950a074e2148ad705b236340e9442983a6071c30385f515522bcc572851109f21e0457281c70bea182416b8e5f15122ba45508441092227ca0e9c2db0b02074a1efca15142628620e9c1d305250f760d2807086ff1b0444943418e4e1e948cc42ed85ae0b7471141d395b62b9207dc1d301f50ba60408b38849309245a6807d17c1092604280811661086e3398f1e84070fd42d0851083ff2d240428c1683bf07ec10e41db96ca2ea40918b5283a702140438abc821308b4084417d839600320b1c009228504ae68b8085174104360048d7e80f32e2460c807919fd042e1b88a0682133ce402540fb94b2022452e40f796fa020459f40cf87ea100c2d14063810a021c03e8c0680830cbc095804106160ed403180ed044645a2059c3f503fd018e197812b00820c2c1da80b3065e04ac020830b076a033c197812b00820c2c1da81a7035a4674250810b01f604245008063065e04ac020830b076a06b4085898b09020cbc095804106160ed40d381a102160aec08680f701da14f2088c00918550426031835b05aa03ec197812b00820c2c1db86bf076a06840d681f7148a269c46389810c72184c194837f02220424521854323321e6c3d187870e6e1c940668a3d02c60bb40e3821a82c717cc319845314820f5428e411186520cbc8b482ef038e18cc520854923361e8c392821a821b33648cf811108fa0fdc02f40fb865e04ac020830b076a06b48ce8a33065e04ac020830b076a06b48ce806302160d6c4ff4063865e04ac020830b076a069c0d6919d12aa0cbc095804106160ed40d381ad021a19d407d8063076e1afc30c81f712c6243426582bb06523a5a086c12b00820cbc18583b5034e06b4059896481f70cbc095804106160ed4067c62902f9018e29b90f100c60cbc095804106160ed40d381d2816703b474d4063865e04ac020830b076a18cc0be4041819e14dc87880cf021a018c33f85c101f604ac0598537065e08f4020804503b61f9c00e40b3819e0434031867f01f6092419780b30c66058c8fc40b381f60434031867f019e244429b82490256042c19780b305da)) (q (ReplayFast.packedGroup 6 0x19ac753904492d71b2436788dc92cf224c362888e86b3259c1ac889092cf1b4436788d892cb1b444624963933201c24b0c9610d961b3c3f881ab111d25863f988d903561b444484915866624524adc53f0a8220aa4abc40307f616f446982bf0a9620a20a8c2050a6902ae0a880ab129d255631781f0929f253c0ff8037007602240438b86929f01f40408b86929709cc1dd42f38c6a0bca4a3c85d06aa21c24a2c497017210f22b5c8270a9623320a8c15112890a7e1a58349106105460a882a3015602246958009010609b2055c0ab053e251c5d9429f853e00ec055803700fa3102055c29f00760fd484f83c7129602ac5eb829f00760054906822d172e3fd42b585d717b5252e055829f0076252c01b897100fa1734631494b81560a7c183803b002a3b9c210893f87f6100c73d83cb002a0f1c9068ff71d52253a2b5c29f007615ac01b8b488ad71d2c3ab83c7177e29dc0558bd7053e0c1c01d8403002a0fec8b184a717ba14542de920d1fee252a055c29f0076100c1fa801500320f1c29b856b06e224fc1398fed16922efc5cb802912aa0f3c3a587510eae1c3c11c804707e2038c076916917a22d7c17080ab10c2023c21e895f16e5255614f803b060e24fc29b856b06e209cc20183f51fda2e5c0148b49085610bc5e483c7177e29dc201840107ea0f2c1fd902d09da140c1e88f530e9612743ab84cf07b211245e8493f87ea255472f8e5b127e255472f829f00761a541fa8e4700be396c72f80151f0208e421e82eb008e22c443081a706c222124aac537053e00ec2b58371060e100c00a83fb078e2d2453b8bbf17b63e0411c804701da03ac5af91eb0e961d5c25385150b8e2f7473c85bc92a30ca448e456b853e15ac01d494f8b7a252e15f8c7e929314dc5524947853e251601d852987ea427a14fc08707ea0a7c5d98e5f1cb6017c6dc8ca3087a10c445382bd0356221214fc3f5053e14a472f8e5b195a2514041817517e1251621784d5087a229a294c29f010e251c4a2840307960f2400a83fb078e29dc53a8b5f01da3c2c023855d0a522f442278449116e176c26a902d17b514a6043817501062d2214fc087129229d453b8945002a0fec0418b4900e204bc294829f0ba62f724a4c94507ea00541fd8e5f00be252458d8b1d01063144859807102de066c93c494987ea017c0a084850bb6409c67d494787ea0f1c5df8db31cbe2b4472d8dcf19da12146524945810e25142f08dc4928b17841fa8bd71cbe2b4402f8e5b1bb233dc08b8cb3004e12224a1c01522d92506315850a927f10cc2178cac8f97116422f87ca927b1f94438835b112124ee3d891f291eb00d496140f796fa03dc044803717391cfe2ec85cf1b4d1c5e09b828e8cab11cc4e9460188d2048c7cd433f899e2bd20a7c5050e7e2d645d684ed0c022f0c19f8b6d029e107e1a28f42829f14142768bad0e7e2d643008bc3067e2db45358a69226e11ec0a7433f867e19520a7c50514d629a489b850909da1cfc5ac8bad0c022f0c7d187511c5a1c5c280814f127623d45e5816d02762eb421a92cb17ae2eb421a848b0cea134449e841f08960fac50d493da3b2130a47acfa30ea238b4342c13b086a3fca300c7170a0a1cfc5ac86010d0a1c143a688f48d0b050c2828a6b0a0214245348f5d1e8639c41a2827905ba043c92f815d168644843d48bb88c0324ec34286010a0a2db419f873f16b2048453585010a1229a47ae84090e2e2eb48f5874b1c0a3e5c2358bcb099e2cba49dc5010a1214140df814f254123d68f58bac8e2f14145c088f50a0a1c5a47bc0c71bb602fa39fc50514d629a447b8b430cd2020c0768ba104e21cfa47bc50500ce17f45d088f714d629a491c85d317a90b7616e8099226d24de0b3923e926b119c80e49338bba00ea08fc11f1d563262492c925026204d40968b568d67083474385b88a5f1b8429745938b2630ba299c30b0a623a82273c5310a66139c35984170b7d24c68bf80c2925f143c138850a925b00d4107853081ab0354527492b8aea166a28ec3390a3924a633286230da61a42493c3211b2d24969138b4d02762df2491c66b0d2d24865c385cf1709247e118804f1c1a0cbc0f6491d9d1e087a04bc031012d1d7e797875e9233153c8ac491786520c844c4491587160b0c1de491195fa243e2cb8f62855b0ab41bb83a4921b0ccc16283b6920f069c789490586660b141da490386560ed2480c327074a3a546cb48ff9d2e3bf201fc03f07cd23f6402880d08ba1eea47dc32b076d039e0738040841b16e410685be91f335c428948f7970223d60448037174123ce274853107960072279cdb709e635522e4c1c11a011476100851c8a772b842da8fee87fb05bc8d9411f8272047c0438cd9006e01f45fd436f81a20e6c6fe41c188de0ff40e0426d84da304c1fa85c906de14ec47945c9980e09b4609809f0036172460a88f711ea0ed247bc38907163be247ac09f002a3b0a478c3b51e263a62470c32b066607c23dfc40300361a1e1c4838b04a109b61368c0902a22cd404f8a7f14fa0dfc60b83bb09fb17741b8426d82a22cd404f840307ea00541e385a1010e301c08582c5009614dc1f5415184da49a204fc151180e302404f84fd04ce09cc59a83710a6e31fa27ec3f506de427c59a41518d0e05440438b3514fe29f41d08c170af2) (q (ReplayFast.packedGroup 6 0x1f3422f88a6844f087c494833707ea02ac20084e5093a2b2c46340e7944a087c055840307f600641138a011cf628a416b832b01ce03048328f1f094619942728974894702ac10f8a0114520cac2514a298156087c5008227144a006405f80c514520cd431686910cca128e50c84a3076d089e2008227043e0fd434a849f146718b41e4843e89470fec6b8438587f6286419b8d71076d089e5128385043e02ac20083f5003600544ba8641066e017c2518a01240a454c50c8317076e089c1468e4091c32384251c40107ea128c08f87ec945302ac00c80bf018a06b42708974944b100c00d8a2504960eec00a82c307160e4a512c3bb070a14dc4bb8265131d255600d862b12a9288e00a80469437006c7b44a1988060fec508c38b24b128062ec85cf1b8d274e2c4883a93830fd402f49978d9620fa4c7c10b139925ee201801b049525be02f8141127f37ec12848ef896e3a12470c3dd202d0e16055821f070915ae0438bae870b17642ee8dc083b70e142b5411f823e076a3dec015078e4832281c1a7008d0f7600a83fb07b9087e28182bb043d167e46886c511990bd643586c510dd0ade1ac80aa809b46d42ac804c843f100c1fa859f056e166a10cc21f05ea086215bc59f127e2b9c57282b70a06084c055840307ea0f2c00d83fb20561ef444588e11a8a07c474686652076259a470c1c7039a25ec42e41d583aa07240e588668f7b24fc5728ae707760fec1fa83cb080640ac2cf87bf00360cdc19588e10f7a35122cfc93f15ce2b944c78d7d0806006c1e48ea70b3e165c879459f81560adc4c7893f1afa0e84477859f112d23be49f898f1afa02ac2ac89750b3f140c109893f077600544cb43a1910615641ac42b7931e24fc055839d07420adc6be859f06b21b3c2ac889e8b3f0e8420183f50b3514ce8bf886c856f0adc28143a1931e24fc0558533074235f2299c93f015623bc29982d70c5e167c78f866512dd167e1d08ae68a6724fc05585330a06084c2cf88ef127e02ac20183f507960fec50083a115ce351481587bd87921ef447183c900320f1c06180c5138206a446288a713a3116445b47bd9af210f43de8c8891df140c109893f0156100c1fa83cb07920fec00c86410c46386481d8ec105f6167c815843b01860e846bc8c891a8a1ef621882e110c1167e00d850503e114ce1d08ae48a07274428189d31c3240ec17d833b102e26dc1a488188a07274c4e888ef0a6602ac20183f507960f1c28187bd1be6167c2b182411b3e1b4443e834910d51ef605587bd12cd140e3de80ab12ce27442cb85330a06100c1e5801b079227fe73a824e93a71ef440d89d10156274c508896693a71ef44e8881b11de0e6487b89d31422223a4e9c3c9111212cc4438459110a10a6316842893a31ef429980ab13a228641ac49d18f7a27fc05548ef8f7a274c40d80ab0806006c477825113a226dc368882a93a3274405549b78c82100c1fa83cb07f619ac81589b693a714cc20183cb00360fec477825113a619042ad8a19205a19ac4db49d38806006c12887bd0a6602ac1e583c91436223c4b38dfb1d0a39d46af89d30c5a221444484b31409286e29987bd143602ac4b3840300360944738893f015637ec6af89d31f22100436882af10d623146a28e0314020b847d88c889437100c00d825101560fec42386c910b237ec6af85bd0da2155442a4a1988060fd42ad859a94230cec70c4a07857a211a500c3a10746343a3dec93f0806006c3de83331401274e20183f507f616f42a8859a8f7b24fc3de87be931b1b148c7882a8f7b005479f4533815614cc3de898d066e0ccc4e9882c931b02ac1ac898d13ff206c4e8c6cf10591ef629989d1131e24fc6be8b05160e02ac20183f507960fec00c902b074217446e185b90cca3a347f287bd10362174442833913fe1f123dec01906660cd440b88210f7a27fe0618ea48ca7116444245338ca602ac4c7893f1afa2c1458383a107f60fd41e5840320563a044ff888f0ba2259c6e18665111214cc35c8fe509662214502c459110d280684189f3076d194e055865306b227fe49f87bf8f7e0eda4f9c38904a1274e365882a93a314544c7893f1afa02ac4e883a1136927461e583c70a6226f617f8e54936b0f2c1e3888d1d52206a4d4c3cb078e232c7548826934f12cc22749a391a61514465453388060f2c1fd83c70a65265e0d68046931f1774055498d8676194a4c4c6430cca3c7a050c0a1190525b6312850e927f0a8c18383f5015625b449f826718fe26241fd8e4c93132c1c2e58b0e9303234c36288d692af21543658856927f25b420183f507f60f1c73d8989127e2c144ab86b3130227524c5c40307ea168416083589313100c1fa8e24930b0fd41e583c923fa143c82c465388060fd474086530c4a166a49fc3fb0f4e0f1c4b682a3060e0fec2018e7b127e255c4c086b292af0fd4822493f815625b4151830708060fd41e583fb078e16842cd835912ae1acc298838f05fe24fc1dc498188060fd41e583fb20561994749497d80fa30fa4b6c0ab08060fec4b68e7b0b9e2c3a4bdc0ab1d1a45fc332896692ef00541fd82c100e525d646286cb118d25b620183f512da27524b9c7f30d961fc24b6c2a3060e25b24b8c8430d8a20fa4b6c96d0806006c133824e92cf259c4b7c6c90da2236a4b6c3f50792) (ReplayFast.packedGroup 6 0x43c1628502855325a43ee427b819624f2098c1310d9602aa064c1170032100408784030036092c1c488fb076e24346fd8319105e21bc40887d710b207e415482d3019201ac1c1827a8263032c44780ab0262028446d80ab0fe225d408d8dfb06b621f2098c1ab12e9028605580a10261086e2018401061e0e2410d42b987921e0a10fc7251f5104c636286c311b1028605580a10262047c15c903b05c621b43108e5114aa087c44f42e38d8602aa10fc4430aa6087a15cc6c31161087e02680ab0d86233c436882d11aa0c740e685ad09921e24219873305c504c636188c68143032c05080aa819702ac065869b12d5032e1ce80ab06b21b3446e80ab07960f241e3821f1d4618943cb882d1cea23540988323057207ec43f863d0a82269c8da82d506ea22f43ea80cb20ed087e36680ab119e04c408f88b10c3a227c4a184430a6e154c416903b11aa0c8c15c81fb10da137c0e6821709f6289438f411f87920064270862709ca047c1988226823f0f2424b893080ef00541fd8077073a212404f880081cf18d4220404d8156087c026896b009a087c07380ab112602863618890809b1fac0508623023e1904026811708020fd400c8f3b00be0bec78f866b02260e1409b812116c90e16634812516a5047e08f80a1009a045c00c8384843f047c050804d022e006410f8385818a138405f421f81ce0e841c288910142013408b821f015610fc56543a18142013408b821f08020fd4311866513121a3c17d8f3a870b0e841c2443f88020fd41e484a50c4e10fa1d0c36700990e16026811f06be21b2098c6cf118d047e81d80a181ce02ac05083588237100400c811311de043a050c04d022e087c055840100320e8409882d70c5e028408989890236127c36386031236047c1c284950fae117c459491b822e270224fc62f01ce087c4448695211e12543e2845f1109046e10f80a1009a039c05586950032045c2008113093e222424a80c1022e0fd402f80ed12362de408d8b64893f0b5c31789890d8e0d344404131809a045c07380ab003204c4062849f092a1b44444449f809a045c00c80c506d318b41e4843a8263039c24f885d026210f4442834788be11643e29179110d04c6073804d022e0fd44448495110a028c1b48353106a21c4120866b068e28a463a813100be2d4a514c0190802043c1e483c70346454c22987ca868f00541fd8c69068e046c3ff807718ea2f9c26781651935127e05583c90d8e127c494c62d087d127e3f5804d022e02ac20083f5093e24a41d1835f069a31d4437885b099e3a12494c117080200644948e03021e37ec1a6885b014621d2494c8b3014621ba1d0c04d01ce223c1d0835f10d50e8602680e7111e087c050834d10f90e16317908e814318bc766404d809a02ac36883a101420e144948499118924a651483a1809a02841c2821f01560e8424c892914031b2446443a18742013405586cf14010e861d0917f074201340508385043e02ac51484990c5e3a4430143a181ce02ac1d08a3706b128e673a834910fd28de1d0804d01420e14055849912c91a461ca82508c07232436388c487430e84311838501421264026821f146e180c3484a378c46190478f866b10ca23861a4887687430e84470886d113e28dc221882c946f013418d821f015607346ac8a37001a154c46a82b90b8a39ca51bc5d50155238602686cd8d9e02aa1d0c04d01420e14073821f01561b341ac88e107411b361e5849924fe23021d0c6cf119d0136073821f01560f2c02686cd0a22143431583a08d9b039c445804d01420e14073821f01561b3444883590b12356451b881b039a45fc42e4a3781ce28e4725404d947a039c02680ab06b2290481d8a369483006c8c04a3d81420e1407386cc809b02841c280e7009a1b3624c8888809b039c10f80ab0796005402683588143028407386cd0fd6224251cc55f110528de055801b0742220c2af81f0814302ac10f8acb0141269e1e483c7134d02863f580a1145302ac073835892e70f2c0e481cb10da233c398c6330a21196606884b7031502863f58a0122fe2804436831b12e6028219ec55f113d0286436821f11c2233c30f80ab105a07346ac8d5501420cf427088b10cb210c444f82e30aa61cc446a8a258f0e171426440a187920284498c627087502863ea8019116224c405048e187962382500c21f07960054500804d9d461894026850a9403006c81d81f112e7110c44f48e18c4a14423f5c21f0d29128e1e5850b0a22156c8fe4385870a128a366c21f159602aa04fc19300d6027a1c2c0e70fca02ac1c286d10fe10e163f680e70fca0e1483a87b9092a1fa420083f507920f1c79d830108a6116c3f54385815610041fa83c900321fcc25286cd0fe2138481d8627044f02fc21f40e7815610041fa8a2501ce06ac113838f070a23842678c9721ee25ca470c385144a039c0d584a3843e02ac34a8acb0fe50e1651280e7034a06ac00c8401021e089c1c783f500be06b41c283b7065602fc470811f099e43da1c2ca2501ce06ac00c8401034a043c1138dfb0806006c1288a2501ce06ac00c8401034a043c1138dfb0806006c160824e844f2894073821f015606ac1fa805f07ba100c1fd8a010b7e0a2480b40e781ce089c10f80ab070a2802073ca2501ce069c10f80ab12ea1a5424d849d918a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ee2d788d689cb071c2c0851089c3190445644df86c20d3c42d436786ce1ef4067807b078e0f2c16786e91be60b441be85370546137c1208323069e138447f887c89c307ec1a7887a89bf223c44683291dfa07ec74b44db8f3e1c8c77e821d03f6234a1b3c2a3019e01ec3de82d1059e0d9c36c8641060e0f2c1e4864d0c16100c20084da86cf0f2c067807b0f7a19341e486ed1cea0d9c1e580cf00f61ef432683c91cea21c400a893d06aa137c42e436780f6193400a834f06c20d9c42d87e309bf45fc7648f5886fb1ef4067840307ea0054023837d103613ec26f8fed09c1137e27d837d1036033c3de8825002a011c27284de89f7033c1be881b06ce1f6a26fc07b002a011c8bc88230352251426f88210db2116441544e587ea391c02f84e18fce0d8440b437d904a00543de8047019e01ec29b83b30dca1b74415882f06fa137c03d86bf07ea391c02f80610fce0b0440b88151f061ebc76544df806e005429b804b0216100c1fd898f066216242e38827094b3d94489437d819e209403d86dd105e00dc3de80150a6e012c1d9810b08060fd41fd82730b36153c41485b90b5a244a17cc81706c2206a10fc07d186d072e1e5896c82fb099c28640cf905a087c46782f9019e05f42a3800c82fb033c10f88cf02fa236441681cd21e221b2067c2f9043e233c416840307ea00541fd80cf108201842d181cb0b1635645c98e150841033e17c821f119e05f446c882d019e073429940cf85f2087c467817d11b220b4067853305460df438f87210f0e1d9430f83cb0792154c46a86a31bda132442b85c50b5a0b0405588dd1122193451c437d8a6e086217cc21f1f3d0b5600a83fb04f216bc0398dc308422f5210fc17d11b2100c1fa83cb0c4a087c49782b78b42142a10fc21f02fa236400a85591c11087e0be88d90c4a0f2c00a850f0ab2012a0bec82d05460ca40be821f0d7e0adc42b81f9059e0b2c2a583af217221b474b8a5e856f087c41683290c920a8c1e583c70a960adc16086e91be623540fd8e97105a152c35f8329002a192c7c1861310da22c415c8046856f20b42a5821f0d7e05f419482a308060fd41e588410b420adc16a82030c1a247216ac21f105a0fd420185a110820adc2a586bf06520a8c8fe82d51162184c48e42d5802a0ae47ac421f82fa19241e583c90156032c050889111ba0e3c10f82c112ea262c42082d523fa18cc8808e750fe60d5c43f42d588060f2c57e82031cba18c445e845911610ade0e38972843f215c05088dd056e429443f837d05aa032c448838f0d7620b40fc80ab065218e43248975133212cc2a5880f117a033410f82f882fb100c00d817d094a0adc05088dd214a0942252c82d02fa215c0fc88cf0a9212920bec82d119e152432482a307960f1c0be86bf23361e8c3c984df03ee07ec46a85351be6169c37485e50582162c42044df919e20b4324854902fa129635f919b0f461c9419482a3043905f6467882d0796006c1e380cb0142224446e82c11be6158c42081ef02f9124e20290ea85db0bb424944a382763c0210dc38f04350dbe31284a28673178c39f429586720dba01cc2950071127e1b289de892f1b24509448d80460f42240c6e30ae51146311852e8847108c228407b8cea01ea21fd28f0e2903fe02a80fe8087010c94543a1803e44b217ec02705f9075e01481d687274ad47aa411d823a1d9a1c2c26314f50e0e5308ff6856f01ec00a80cb1122100c1fa801b07f60f1c15b85a10b360b042de889f1fd235ba15bc07b0512215c00a8ee7056e032c44880a111ba01341c780ab0bb210841c189c103560e4a1c1cb45132201ac5c182e3834a203a15bc07b118d09ee1e583c7091901ee055827b00f625d206bc1cd11a101ee05586cb05c6100c1fa89d507ea427c026801507060fec039842104f602ac4ab80a1056e035c20183cb078e01ec29b85d50b962d145ec806b0b7a203429884b706223e1a03dc04d002a0e0c1fd8073015601ec33b8330870709ec05580a1056e035c03d804d07ea0f2c00a83fb078e37cc46982e305860b044c5895b132e01842c683311dce258a19bc01507f60cd4820433186e226b2171c0d700f60eea15bc6cb11b509ee06b833700f602841dc838f071240ec4378355110107560ea8827102e073c409413183f207ec42940d7856e032c098885d0c3602ac44189430886156429b85531036222c446831d039a07ec2c484df09f6174406b41a382ca1702098c3c9079602840658893034639d481d8889026209ea0d1c0cb00f640ec444813108020fd431a88ea8263032c05088930146221444780e7934e2812051c3c9017a125c073407b81960b8c44480a101960b8c4498131134e221c03d811f110a06a4198407b85c6032c098811f110a028444989a7110e013420083f5002a0fec00c87e5094a12041c1903b1c7e068c42e80c50a6e01c402f80a317d22d5c03d837119190e0e442833188b61f12171c131014210041fa82e3023e06ac25281ab003206b406083f500be10040d2810f0c8200544b487f5071e3b144d382a301c20c1c80a42e3826202841718305071e0e2410d88810c520d5443742e385c604c419b83b686330f24313844085c7028446483a702620cdc17191130cfd0b8e2018a1b058215fc05088c90802006c00a80191bf63a14852816d1ed2) (ReplayFast.packedGroup 6 0x369c03f8d3e84fb197413e88cb056216c4171c5891b4d09f61c387b30f1616cc15886a3186601ac40481a50437020468d419d87f6100c2df885711aa237415885ad1866020403582e31a3505f61fd840300ee16fc081801500e6033c373819d10ae23540be88d8833b01dc37386bf07f6100c2df8103002a01cc067819d060a0dcc10d838d0c66115c13e88d702fa236a13ec10304fa202c15885b100d630ca13ec65d070e1ed439682b104f9115e42c885510a621142d690ff069f14fc3d78f82833b0ccc0ce8859076a09ee20083f5079200641e384d109a606ac0d2844f00be1f7c08787fb109a12ac677419d87f6100c2df801500e60ccc08182b104f616bc0be8c3300d60674406427b8562235c2d88c3300d6202c0cec1a5076905f615885af0a7e368c619855d00d6020440081a51a3503262ad817c80ef01dc00d84030d2101de20183cb07f60f1c064807b00ee1b740ce85bd040a14c4136c557112d0676064807b00ee1b74427810302a30fec00a8073019e0fd415888c30b5e30cc03e808100d62e9468d8807033a017a081c3cb078e054203bc0c907f6005403980cf078e0b5413d834f00ee040c1368d1100d61ffc2598d1508ae112444344b3896e2222081c0cf060e01ec0818883077b190c00a8019078e0fac28b8f5b008a12dc25980e082070f1c1de83c9078e113c4438449013f02046164077869e0b5413d80c900f60fec00a8073019e027c2a480770332190c18383fb002a01cc2018081020616f461985c5008a16bc44d45c58b5e1f42081c3cb002a0f1c081407787f6005403983f500c62ddc03b805e82070814298855722e6200203bc4030796006c1fd83c704a219bc80381030b7a01dc2bfc2050ae7155c298454987f60054039809f05aa033c35585491a36018c5bb90270b8e34622a4c199032e152428b88968a931b6425b84b30f76203440287d9128a116440143bd810230a21a7c2d504f60fec00a8073019e0f1c42383bd1a22064c2b9834e877b211c16a827b019201ec0678549077915ce3fd84b7109d152642485170db212cc42a884d08ba01143e04517878e1bc42af83ea877b0fec00a807307920f1c1a78d150892113c426434f8332064c3e091df0ff50b561588a0684f7032403d869b07f6005403980cf07920f1c13d86d909a2134c227834f077a405c28b807d173e036c733846705a9145e59c8c2d1856473c233844924021d2a1dec40307ea006c4b7434f878e0f2422783f51852361c03e8b9b00be2b440d4819f19ae059447e427b819e0fec00a8073019201ec321840307ea0f1c378827b0b7a0ef46148d7700fa2e6c72f8ad11cb636146fd8319191610d443a834f11090ef603d86f104f6230c067840307ea0ef40be859b0a8e145c2eb8da68a8f3d1c6d043bd860e157c23e42d5909a01ac54b40c987f60054039885705620324065889106ee0ef40c786bf078e227c46386d907d6236429b855d05a90ef644882b1019e0f1c04f880f077a344446389a7096e22f42248d14877b06643ea8659118d032606480f98dba231a064c33307f6005403980cf08060fd405583bd0192236413d8ea30b7a166c19c40c98156215c158869b0c9218e44ba81ab035a06944b0811b101e0324035887f01f22fda299c889109e027c403445b916e116c45344c78f9a14cc45b40dd88020f241fd83c7089e114c06e84c688af0f241e380dd08ad150630d860f10d514ce22e88c488b7116c3e6452f854214a61c88f428a07068407d851c894b0fd4483805e870f16cc885437d8f9a066444443379c1209da16ac327074a1d143cf864b0c1e184446740cb819601ec44840a180f6028446e42b786c2223a0e5c8cf11160d84433417d88060fd41e581cb0c4a079c15b40cf819e05f41e383cb0a6e3aa411681d90a6e226c29f8539113a072c44c417d819e08e40be42c5858a0b0c125417d88060fd40be859b06fa0b54132833685ab0fec20183c70796033c754837d057e16f40be83f50b360e1c465885104ca0b521c3c3c70796033c75483f50b12235442b85af1b860b547238a9c86fb05f420183f50b36018419b836786ce274c42043678b1a162c467433797a600dc2108dc0866319a427f8085168505f606783370662079c0be433188060fd42d08330866f08e40674331845a1432085c5a721fd033e51180cf00f60d9c1d9837d0f7a14dc35f82a308020fec8bc810b0c821b9436d84c1060e0cdc10888c9116e201c1c384ab0c761ecc391807b0dca0a8c10c81c722fe219418e836b043a20e40fc82c1109d0846068877c8217042c46282a3019e1ef429b807b06fa042c37383670c860c1c19b850303f207ec42780cf00f60d9c1d987bd0a6e100c1fa83cb078e0b046f980610b4220f44c7858d0661042e06787bd06fa0d9c01b807b076614dc00a804b02161b741d483af0546100c1fa801b094a457406881831f0e42ec266898f01ee19f4198859b0b42153c16082110a5d129606787bd06fa0d9c03d86dd22f214dc35f82a3094a0c440fb80410a0622ec46d880d10d618fc32e80cd070e12ac169831d0de9129606787bd06fa0d9c01b807b076614dc00a804b02161b74151840307ea0fec294898f0a5e0b042d083310b1a16242e384a5107514be20183cb07f60f1c2df85350262140c48988550b5e234a281c32911fd)) (q (ReplayFast.packedGroup 6 0x306432d80810bd633fc223842d01da397c18c88a28293033c007840307ea166c00a80470192072c02f8117029235fc01480091862020468c80ed1cbe2b446498d930912337a0a4c0e1039a162443640e18b1220b203fc00f08060fd42cd80cf002a01dc03f8e2b008e03261fa805f0806006c48381e513e501fe007801b03e2100c1fa859b00c20d9c0ea8087172501e6201801507f600641e3820d11e616e203bc2bb057a206a007c07700fe003c07080790192079c2c4886706aa090443c40c980ee05241c5833301c2003c03f807b019e0fd4030836701920604373807b080200641da858d035606b40d284d3017e043c154418180f61b742c6883882930384007807f030216340a4418181c201fc03b824104f501e60c280e1001e160403f80770402033c20183cb002a0fec0c0827706ce080c064850d0aba17b411d80490a3a01c403c838b1c0e0ed203cc3cb0806160413b8367040617b403d86e900f20e6470340798b0209dc0a4825904ba01e20c0c0e1001e160403f8077019e0fd400a806104820604286855d009209ec0f2c38b094906061fa806100ee033c120805f030a038403f807b0402100c1e583c9002a0fec13d833307160ed42528181047a397c0d58e5b009201c421e855f05c6475a0c2c0e1001e160403f80770402033c1e582d905f617d411e851106ce09dc13d83f500be0c1417d8309079200541e383b5094a06ac02484530abe131a070c00f01c206120cec3cb0e61061620183cb06ce07a4319820281c30b5c007858100ee033c1fa801503ca34e47bf82771cb6394c85d805f0e920124070838b1205038603f807b00ee1ba43788399077a135a007c0cf00fe100c1fa80e10b36032413e818500ee01ec374833d033a0e6403d801507f6003c8fb86a70aba35848b98070830b0b5c16c827a801f0f2400a83c71d4e0fac00740e1833a01dc10080cf030a038411e418584fa067403f8077019e0fd4196827b048201840808149906a0d8441840e185b609f40ce807f00ee080406783f5030a09dc02f8241029203848bf827b89be251a070c3fb002a01c403b8201019e067403f807b04fa0cf43748399062e35843558019079200541e3844f01c201143f384df110505260678077040206740c282db00fe01ec13e833d002a0e5c8b9855f0dd21bc41de8148830b0fd4030827a82930fd413b805f033e135c0a482d5030909f60ce807f00f601dc10080cf08060fd41e583c9002a0fec199838b047a09f416d827b00be01842528181076a01240388e5f1cb606ac2af855d23ae10f469c82e38dce39ec353863684fb01dc10080cf066608f41c5807f00f6100c20083f5002a00642cd85a10aba012425283b5120e3c2c0d6824102262b840ecc9690fd9040658a913f0201067603b8201019e100c1fa819d03ce01842d081d9066609ee171914283b30fd4201819d03ce1684030807f00f601dc10080cf067a450c11882d4833b01fc03d827d067a09ec20183f50b36071c03b8201019e0c940f2819d06760b540ec419d80f60f2c1e386e91be603e40ce433d8c82190c374432587ea006c03081f322860cb416a427d88060fd42cd80770402033c199827d23ae0b8e0048b0b05a909f6199840307ea166c03b8201019e0fec73d827d05ab0b6c00a83fb00e2002476991671afd09ee20183f50b3601dc067801507f609ec1c584a505aa01c48a142d58716129416d850284f7100c1fa859b05b601dc067801507f609ec320851d00e209f68b5914284f70b6c03f807b00ee00541fd86e90c861474038840307ea166c06781d9019e0fd4030914283b309a48a1419d8396185c03d86bf033a2234447885d1bda26fc493419d864a06741b0886a833b185c03d86bf0c960d843d188690eee37b20a8c8cd0f9e117445c40f9934614e429f88cc80ff01dc03f8151057a224419980cf01f2420a03fc07707f6100c03f82010339054603f80770402100c1fd8151033b16e40ce889e82a3227c1e383cb00ee37cc46a830707f6100c03f8e7b0b4e07642ae855f119e23640a886bf04f603e4448427b864e365c3cd878722120bdc480819903261f5428e880e82a30e640558975134e05420cec3cb078e15ca0a8c201002a00640658915066606b40d28e7680ff01dc067840307ea0f2c1e38df111aa01fc2d688dd073235840a8859b0ba605f60048ffb1afd05461e3889f0aba0faa03fc07707960f1c6f888d5019e01fc06488d90a7e05f40a88da282fb01fc03b8201019e0ad415e88411122079c199823d02a3157444f407f80ee0804067840307ea00541fd859b00fe0ad415e88411122090419991d710fe01c40c087f300be0d4c13b81e510d901fe03b83cb078e37c446a88cf0a72100c1fa859b019e36046d38da309f208cc6a84077819e100c1fd80770b7e040c03f80c902a2215c46a88cf11ba0ac42d88539067a368a0a8c40307ea01fc064859b07f601dc2df8103019e054416a817d11ae216413d88d082fb033c1fd840300ee16fc081807f01920fd42cd815105aa05f42d88da70b123d1c2af889882fb214c42885ad05c5054620180a107f616fc3728151109d01fe03b80a107f6100c2df8103002a01cc06783f50dd21b9c0be859b033a01fc46b885911a20ac413dc5af05c501fe35f83fb002a01cc13e885310a209ec2d6858918be) (ReplayFast.packedGroup 6 0x3c03f8213057601ec371830708a2060405580d500f106061e583c90406076c32280b70c5639f203cc00f0dc6114418380ab07ea00344aa898911b601e405b89810b5a368c7238bd5001e262403c8b250dc6013400a83fb15a60dc46f3812f07ba25dc719898481ab084c2a586c5001a25544c480cf88be1f5c22c9179117d01ee03f82bb001e0c1c07080cf0a960ca430980d503022474007807f05760c1c07080cf01aa068405b81810c260f2c0e3919323da0aec03d88cb039a21a20d0c07f019e184c00782bb060e038406a818109961e8c3c987250f363afc194854b04260f2c46481a1034a072c0ef88c303f616b410b84e50bc9077e1e38919112d072e20183fb0b72153c44b41a587960f241e390e10ac6182c32d866b055621dc4278381232e37c20d0c07f019e184c00782bb060e038406a81810652152c315862f118221940c2c1cd1239060636288c881ab152c109842b07922624315862f12aa230443281cd112e00342b1849d08b2035445b40cf81c2231205bc3cb078e01e4296407f80fe02dc067840300360b120a8c5b109f503868c7800e81a7005478540cf86661afc3df40b7904a02dc417838f00fe1afc00a8047019706b44e340b780fe2634007407f801e02ac371807f104a003c05586e304da02dc00780ab0dc21b8c215801507f6032c03881a10939032e05580b70756003c36b83fb080616e411c801b1ac2092c11c83ab001e1b5c1fd84030b72358437186e108560fd400d82510cd6440c876890f0ac2011424e40b7801e02ac36b83fb080616e411c801b016e08a48eb897b13e6241205bc333002a0fec09783b480ff003c05586e30dc21b5c1fa83cb002a0fec1e380790a5a01fc1d983a9104a2414161806100e60cc411680f918fe250203fc00f01561b8436b8015078e01fc1d8920d078e0f2c03c852d015602dc07c80cb1ebe151a065c00f0b02032c16d837e81970c4c578823d010e395c53540b7801e0f2c315850b030a143c2cb868113ca0dfc05b80c98e362a1c03e8a5c816f100c00d83fb225e3faa03fc3c70796003c36b80790a5a1b841e4807f040603e4199862b0a160614287868101f644dc18283b480ff00541fd872b025e0ed47898333144501ee19481fb0a860d0410e400f80fe01ec00780cf07ea0f2400a80470f0603240658d7f0142017c07182df022e02dc649843305f9032e0078015008e01ec19780d28193003c00a80c922f2011a064c5810192032c03d84030796006c1e480e10dd20544319818113fd038603d90f10a6e0324065807f001e005402580e10aa606944168891119e235419181fb118e087436c871f11ba1e1c2d684c8834b003c070807b21e20054025855305ae0324065833d07960f24314860b0cb614dc03f86bf0b12209c44588cb064607ec460821d0db21c7c4688ebf06f606762d686a082a305440ce8589048d06762c488b082a30f2446688b902a211643c188a8830307ac0ce4131910a065c3f4410b8f92066444240c980f6003c064807b0656033c1da830d0082072a069c40307ea166c85c85a08193005402380eb008102860b18d7e80ff003c067801500ee0b5415d82b50552204c1c5824110320d6c0c0827c80f701ec15d800f00f60b5403f835506d6204c40c8241055101fe15d881680f7003c067801500f620b440b807f06da0d540d2407f801e083403dc07f0142236443582b700fe028412c80c9113a153c46988d900f61afc435831d0a6e003c0678403002a0fec1e380d311b616e432e85ad1b16136c3d980470d3e45e422488ba81a701fc05088d900f61b7446240a1801e005405080e3008d028612c8537019e01fc06480a105f615048cc87a30e4a0ca40078015043a07ec069804b0a9e22341b0886881a7096429b8329019e01fc06480a105f615048cc87a30e4a08740fb81df06121e6c75f80ab060e003c20183fb0dba06b419a810b0a9e16e409881e523ae03ec069829882170bdc0fb83c71142042c1c941df84b214dc067807f0192028417d854123321e8c39283290f8e153c0ef87d0864b0024619430984b2033c03f80c901420bec2a0853723321e8c3928329001e005410e83090633153c025430983f6230a17dc0cf00fe096406480a1065214dc436889f14be153c3d188d50e4a077a050c6bf06b225d403d80a1071e269c45e82e308ba1f52171c1ad1c1d06963ed88190712060648380468293008c82d40c984b214dc03f800f019e100c1fa83cb003600541e3859b03e2158c0c082e3034a38ac35f81491a9e0c2402380c905f50c26067800f215a352433e882d10da236448b86151239052620183f50b36033c0078181029238aa17dc6e91be624fa17ccd45199635242428c8085c7033c007818108060fd42cd805f1c55060600d81f108060fd42cd818085ab003c15d882c85530aec158881484fb0aec3ed427b82ba2b7a12cc3c7001e0054906420d85f220b2101c95b1052152c46941cb801e288a0d2c0ab01963ae44ba41858796143c72b850a80ff003c03f80e18c4a005402580470ab2269203fc00f019e100c1fa801b0b3607c403f80e104ee06061b381d51a9d0386067807f060e003c00d81f108060fd42cd864107960f2400a83c7008e03248bc80cb039605246a78ad915aa35146a380e109e213bc54e84f70432193438f80090c16))) (q (q (ReplayFast.packedGroup 6 0x1e6c3d187871d7e1ddc05e887101a622343518847048220d40e78df881a71afc02c8019001e1b7c447862f10ba18ac44583210a8a18340698077030a206a069c00f00321b5405b80590aae220a060c2d705b2217443883210c2a02f43d9879f0996192c29b853f136902f6331838107960f1c15586a10236211a03cc0590032003c36a889308060fec3228e7b111a16b4587807916320164007842f00f70da4442407980b200640078647110e1b7c44784950ca5006602c888900f601e400783cb079202ac3448683017a05443058019093621941af87ec803302ac00c86410181006600c88e9001e01e4341868907960f240a8860a803302f403c800f0d120f2400c849b044d02f600780790d061a241e583c905ae182c32383030c8212ec263840107ea479474f4079801e0fd403c805f017a0b5c31791e51312035a05ec05911122194470807b015602f400783f500f2017c02c866b19a23c8c403819301a501ee0a8807a81a70fd403c806100be100c6fd8241057a42ec0a08f1904ca31cc1708cfe81870e94156837b10b102f60a880c280f3003c03c82a3060e01ec05580590186034c791866b0179038643780dd87960f1c15586a1108a169c2d68df110d1035e06e836908b502f600782a3060e01ec05580590dde188c4448877069221941a687ed23ca02f406e845a81a701e4151830700f602ac02c800f002a0fec36989890c5618bc06988c510ca230419389270f361e943c386f706ba0d2441c8877048201cc167884f055a1a8c0c7837d11860a5429940d380b2222203dc059001e034c06b807a81870164007928f06fd01e602c8889001e040402c80e901564a3c070815106fe09dc43b805901d202ac947800f06fe030c03c866b19a2248c79181b712aa0e541118e0682a30af418340e182020d2403c800f002a0384432410180b203a4055928f001e100c00d82bd060e0dfc080862f02a1040615e805901d202ac947800f060e0dfc061818f00f2006c14f81c90c460dbc49181f3020220ca0e4c2bd00b202ac947800f060e0a7c1bf801b0dde262431581f30342040441d81c906f22402080c35d0202162c43341c9906633443fc41a190d60d7441f41958c262182065c37b06ea220205ec0bd019506461a4887c82a3248c12740e980b201ec35f8059001e188c3a380d394022222061c0790186034c074411b8b4e16b46f8888c81d3016400783cb0792005444488c50c820af4183860b0cd621dc1a4834b10ca20e4070d1e51b3e011a069c0c300b2003c32480d301561e044c486ee81a7192406940c3801e18bc311862d00f200640ad80c30183229c8bc89d1118901e60078079018218b4311849c8183038402c807903721e0400783cb07921fb453380c10c15038602c807903721e0400780ab111203844c48a0081c31fb402c81b90032419449240d380b201ee4b2888880f301e400c800f080240f4902805907960f2403d862f1d1a4a3c305407b8fda0164444835f10c901e603c80ed03b101e67a487ec80b3100c00d868700b2003c00a80790dc60b8c74c83b680f3016400a88f100f2229c07080d3001e01ec00a8019078e03b405f8047232608cc1f540e19466003a060c401003219ac34181131e91016600780c10dc60ea41d986e10dae0fd403d805f00b224144bb82c107f6100c2df88c9118a2094427854b0b62263c552891280b30a8c00780c10dc60c1c1d986d707ea01ec02f8079080200541fd83c70fda229c41c862d00b203a40ca81910f9a038440340e987960f2452c83570c1619ac43b40e1a3c6130470a82108183030405580e901c21b1446240e981820a8c183800f01d218b44c488c881d3030403c88a681af188c4c440c180f601e400780c101aa22cc3f4838f0236035c4308f4106a621d206ac00f019f0f2421440c181561b1400780cf01821a52067c079001e125406740c185460c1c03c800f08060fd41e583fb01821254270902a81830a8c18383f500f6017c03c800f0802006406a88ad0fd241d44db80c1022625a206ac369001d01ee00783c9003203a40e482a301aa0c1c0a88499090201ec4a581a12202271c47180c282a3072415180d5060e03a40078079002a229c24d81510d2a252c0d08e99077103560078079079203520e4c0e9001e01e41e483bb01ab1b8c06a88a68343100c20083f507960fec1878389071a40ac8fd415181720542074c0e9001d054631680ca81d3069c0d583c9231e127406ac62d093610ea067d18f1159032e1e4849b088101fe074804080f3003c8c7807880f7003c37181ab093212044a5815a80f301e429b807f0576003c03d86e3060e035406781a110d60c740a881a501961f4a0d2c31f0e6a1c9410c415187960f1c1858373071628641c6838f10aa14d440681f902a201ac3948216834301fc007807b042610ac00a80d7061a010402340d79d361b8c00c91011c6606b406040cf801e01ec37180ab0d8a1b8c067838f221e032c3e540d58dc602ac1e581c72326035406b862b0a2226242cb82f5039225c206ac1c7079621ac0e681c9119a20fc3158aba80f301fc15d800f00f61b8c18380ab08a201e40e3919301aa18ac06b886b039a233206bc1c723261b8c05586c501ae443c0d081cd08b222e20d0c45910c5035e06b82f481ab071c1e589890a1e0bd40e6859e80f3) (ReplayFast.packedGroup 6 0x1e40558019001e1b4415e83070182380c4c480b70c4622b443588cd101a0b4c18d819306f222744d388bb0c7e033406180cb11a6034442a801b009a073c035883e803721ac00d81f300d709040c8404d801e01e402683071312188c1fd80150032380c038806b06e2033a068c1fd0b5e393a067c8cd001e199403c83f507320afc35b8061107e3fe42c58b9280d7003c00c8e0300f2013418389890c4620341fd801500e2306467f806b10aa0e6487b84cf1e79032e1e583c70afd030e03c80ab0da2003c00c807b017a030470182bd060e2624311880d119a21ac1fd801500e201641e583c712aa20ac0e6800d0ac637cc42a82cf00d63062060c2bd00f202ac364801900b2003c4b388d110de047c83a88b311421f5c22180a3105d02f603c80ab0032016400780150c5602f4183898912ce41d47518046817b003c3158059079601dc15e82b5106a079c55d40b781aa0062051c1cd034901ee007862f05ae262403c80ab0032016465b896680f3003c00c86df00f602f431780cb01a60b5c03c80b7064e0fec20186d50a2a16e435f83cb07820f24060837b01860e940cb81990146035c309864b0f361e8c75f87930b5a1a8435285e50cb6198c33080850c1603fc53985810d2e42b455b40cb8a2a0f2c29b895b01f207a428740c38e863afc3a2879f00f20dec05b832700f61afc32585e70339030605e8079016e0c9c00c800f0daa1afc15e80c101861e9437b83a5032e06643fa91e50fad030e05b807b0032003c36a853f00f20c9c35f864b0c26033c45940c1801e01e400c86d506f20ddc065881110b2334412087f506c6210a05ec0b700f601e400c800f0daa1afc05e886f0a7e0af41a4888101820de44088cd106be1fd2060cf830f4a1bdc1a48881064e0e941af81930fea334440840bd80f20af403c837b016e01ec35f80bd01820d3c05b807906f60c9c007801907f6100c36a807b0a2a16e435f83f50b5a14fc35086a51f0617a4254879b0f4a0d7c18387870dee146c1d281fb03fa063c0cc8193010a030c02f87b90fb61f643ef8a730a39030e00c800f0932135a060c079016e0c9c03d8019001e1b5435f885b0a7e030407085e70c961e9437b83a5032e064c3f08cd10ff9030619387b30f6e1e7c37b864b074a184c0cb819910c21f844a287c2817b01e41bd80b700f6006435f86630692037419387b30f6e1e7c37b8349074a0d340cc853f0fc21f0c3258945032902de03c8019001e1b7c05b886b032201e400c800f0dbe02dc435831b0daa236c1bd807b0b5a0af41fd84030a2a16e435f83cb0792005416c866b03420904039885503fa02f4305862b119a1a8c3c686f70e5e0e940408280817b2be4587826504ce108453940b78032003c36a86df11b601ec2d68079057a0fec20185150b721afc02c83cb07920b5c31780b710fa19ac305830315f22a8c8c840b786f6198c35087b70dee030c191882b1b3e0d2c41f407b80f2006400786d50dbe1afc1e583c700f6236c46982bd06f602dc060865b0cd621f41a4889d10d6155c4158323017a030e1d2834d03321fc48f287d28183006400786df00f6234c32283cb0792030443582d70c5e182a060c019001e1b7c03d88d30c8a01e41e583c905be0d2443e82d90c16030412081a0818301ec00c800f0dbe18ac4668079057a234c36a88db00b2100c1fd85bf10aa040c2d88955059e20ac0e68d50817b1d0c75f91870d4210dc42a407b80f2006400786d50d7e01ec06080bd01a2034c07480c310de205c1bd810110ce466c480879b032e064c75f87e10ffa0384668866310b5040600a83188187191407480d300f20c9c00786bf07960f2430a8349018618ac183837f0c16144433581c7123a2062061c6bf1f061e7439980e901a2034c03c8019001e01641fa801b03e2030c03082d103aa43ec6a28b8906ba0d7c90b87dd09323522061c0d300f21afc7c187a50dee0d243d187250c2a0c9c06182411032061443c40c38036191403c8019001e1b5435f805908060fd41e583fb078e16fc16780c30a6a0c1c0c981f706fe38ac128805f19a21fdc40481cd042d03a606880790032003c36a840307f6040c2ab85bf01d2217c1ae883681d301e4120885f069221ca069c2bd00f1034603c82bd0032003c36a80790c8a18bc1e583c905ae182c33580cb064e1afc069879b0f4a3afc37b83a50c8a18bc1e583c905ae182c33580cb0cb60f1c0cb8199032603448f287d705561a8421b87c081a3196c3fa87b90fb20aac19780d11c3a1f7a051c0a305721ee206bc059001e04c48f2810a81a7003c322862f07960f2416b860b0d0601e419386bf002a365c32586131c9222a42a78551009502f603d8079064e006400786d50d7e235c15e837b017a21a406983a50e8a1e7c3258613019e22aa060c07b00f20c9c00c800f0daa1afc05b88d7057a0dec05e88690c5e03043d286f7074a034e0cb81990fde47943e840c18d7e0f2c6cb864b1196184c28588ab0d160da205ec3271f061e941af83490dee1fbc43d83a519a2064c405407b80f2006400786d5079614dc2a2854b016e26a4414862b0a16143c2cb81e9107a0d74434407980b21afc00780190daa224c03c86df111e03041e583c9017a182c341834700f502f602c8019001e1b5444986df111e1afc316862b0c5e2214445885d124e)) (q (ReplayFast.packedGroup 6 0x402c3a5875722c646dc5c0411980b2006452c8781032a06946da8119169a009c4928b7d086a12142e0912b2142119c5bf4019838200620e4cb810b9a2e120e0c059045a09c452c878103820b44165829120f60fac03fc22d04e214145b3923100fe3f020e0c037170a46dc2e684fe823340dc1f5401980b229643c08195001e00bc0df826b1ce20b94553400780b2001c0ec80070032016408c81c9006e2a941248137039904665c18119001e00dc59a8b4d038247ac3a5875707e22c0c5bf41c1806e2cd45a6892123d61d2c3ab83f116fe11b4067411996ea00dc59a8b4d05c224945be843520160bf43a5875707b224940ad8b75169a0b8421e893908ba45fc4ac400780b2067400c8059000e04640438c7302a3096c94b4119810e33fa003cb771706001c20481951b7a0692073d14f15710376007856f0812340406e81c10be2147c89c84ea800f2dd45a682e1005209540ad892516fa10d480587530e961d4438e87570e1e02b400580071c2e38840e883db170213b410985150ac60bc421e89388033016407381d902a2039c00c81190391076e01b842082331e0401b8aa50a6e3fd43aa870100fa29fc14782b3022e17042398efb1e620fac6ab8ab080330544073805917062dd41338059081204645c290f91ff21a342b78289203e006208cc00f00b200dc59a802d0052102452c878102322e0411c82cb150209e427681c107a21d2c381875722420f641f885cf02ba11145bf894f0e261334261415181ce01640a881d996f2075601b8eac82a30164073815104a607540e4807d006e2a940d08c0c83ab099c5c1415181ce05440e4807d006e2a940e7cc5d039b13d40e5c25b0291072601b90a882a301640738b8316ea2df401b8029166a00b421783cf0e9a1c143ac83f107b22dfc222815109fe04642ee8b850377253c0afc6ab01a9054601b8b3514b21e0411c901f23ce0b4413c8283170a44842e7815d129e3c9472c40e780b206ec073800f04ee15d420482530f0203ec0ca819d005e36f40d280871a36173468b85cf129e404427681c10292045c09290b10b81039e0dd8059032a00bc0738f07081215d40a8808702be346a0a8c575081205445bb41bb80b206540ce802f1e0e069408dc0870236344a0d2cb770ba62e120d0c4f51b0506765bc80871a1d06560318b7701062cd208dc56716ed016608d8d1f00b209cc6978781032a340c7238fe30816045c69681a1026231da0cac11b00b206546428d2c832f04ec4ae4195823601641398d2f03273ef408b895c823701643c08265023608b4098838505a104c60df909f07f209941398f8d0262065a08dc059032a046c13281930bae34920c9c23923ce171c694411b80b2427c2058fbd022e099408d8f8d032619f44ae819d18e1064e63c8d0505c2097427c8e210b8e06ec7e68d348237016408d909f07e6102c1fc8fbd022e099401683c500a617040d2867d12ba11a40c9823923ce343421791d0832709940068f77032634320d2cd051c52171c3a58d350eae36a414484a71bf614542e141a18cfa067621a8d4d2015065602c8c8500b2046c1398d27005a1e0469982651f7a427c08b83f3032a3e3463e843520161d2c3a887570e1e38b425392cb0a2a350471a8d3f033a458c6858d3b070a1eaa0cecacf05c202a407181191a7608e40238de505a1065602c82731a4e3ef408b8d33159e1e042e0815508d2065c7e48d0a832736a47e682890ed5064611686068237016408d8c85181a30241398c131f7a045c4ae8c05220a4ac202cc00f023606440418d0f032606542058e53215a017c0308c730b82045c047826919fe38a42e3874b1a3638142bd878500b1065626e81910106343c33e819518e6066621a900b027635320cac67d0b02343c55e8781032a1704094819719fe09745d34197801e3efc1348d8d037e018417283f91cda3fac1c885ef0bfe3dbc8658e011fc2142a0cac145217601741f983f707f202f477585c70482176468d85bf0d5600ea0c9c083204e34620c8cc07204e15e20c2d26b1f8106062348fb882bf173c2d0868b007505462e985e30b421a2c6a141318bee3faa08fc00f1ce206fc17282970a9a14ac30c411ba1863f7408d4105801e3b8c2068d01020a017a08dc11b0b0200247fd411ba04e039a085c427226d040e2ba86c08203003c0af40ff9bf636a207cc00f01aa434c6fd40e988da439a073c0091a4d038609e8f6681bb003c2b7841b0812172481640d78d02404a06ac4171ae1034e00780930039034610285511d0d033e0078706819b10142f940cb8b7623e420984e881870b844f840c19af6002461640bd801e024c0878f31031609147ea40af815e35e42198c8c815f10bc2188c88815302bc00280a8816f11cc8d640ab865a07a48fc40a3810e02142bb8d0e80f72de45bb808315b62cd203cc00f0412083c00e4077801e0e64103401f803e4a32035c3c508ce3df202cd0bd1a2901360178f071b01006e03e8c288033092c7369052802b152c4a8400f802a006c29b80790156016400783cb078e177c4b38307131206043158ea901f1005600d853700f20064007801520ea250c024401b80f601e400c8059001e02f400d885d1116013408f9075110a1f14441844300ee028c40d404d80b2006c03c80ab0032259c44780b701ce221200dc0bd00f6) (q (ReplayFast.packedGroup 6 0xa7418e8083023e048218ec00b00ea395c2c082db04da0a7480b80c91cce2d8c242811f1d5d0a7614e82df810617845a1429d97422ce401690171cce02ec757813b1f6e2e7c2ee82de83bf023c235915080eb077c20d829d00ea05a406e42fb824a095215dc2e113d9077e00583d5061e077a149cbab171e2f047e88b6a84f704ec19e425589ea05220efd02703bd07ae1a68c2683bf002c0ef81eb042b2d0c2f08b3883d7002c80b81df07aa020c5c48ba1005240343a5875707b2129c28a80db082e177485b803a83bf405c03e8087185e30647fa87550e0213d412d82b3051e360c5fb81171856075e2398ae11265068e5a18b371672068c59841d182521e120d1c21504aa0b840eb410586922d8a06ec29d0efe3c1c6fd8f10801746dc18281eb07aa15bc06e800b081a041457690ad2176077c02c8089184e30ac61691bf17c9002e7ee800a805700bc0d1400b81ba07ac1ea901706a60bec0058b39183230ac53c8be501da438c86f827b1859002e80b82fb07aa07ac1a98293019203740438e67166e00ac005914480572cdc01480ed01263e9c871813f20ca10ec5a0847b0055002e12a8029086a0b84805813b0ea61d4438e870f015a002c15d81d085f70f540f58353202e0a4c06480dd0b4e050c239853b063a2ce417d8023069e00ae8a98fa71e6210ac7ad83cf1e521d2c0158e6a81bb409c06e81eb07aa3f741a9c6670112016218ec0870639037681380dc869b2fdc615848517c903760f5856f01ba0d34064901706a60d547338b37166604a47e843558ade0d3480b808700462fdc1a48c2a86a7160416d814d0a760d4c18e8b3886a7053420480ed010e008c5fb8c19024a0acc12d86fd02921d3c27683cf0b3610ac7b68f91018d037606e8fdd202d037606e81eb1fba048609080871cce2cc42428b3282432fdc61584851d5d03760f580dd202e0d3c5988b37166616dc01382e1024210cc7ff91ea869f021c60c81511d5d0d3620d802f1dee39ec0fb83fd24310d1e7168795259600ea05dc0ed1f4e04fc86f816b017507ae8db8305204e01f40418b8900ce405c01483d5010201640f58b51068e3e9c871842b173e0d2e23083ce868f01f40418b8900ce405c0148b63068e399c1a4c28b03010d1e2b7834683d7020c03e8067202e0f540408059069207ac733813b086a402c3a587510eae38b41ec92cb00761e5406d41eb80ce405c1ea807d010615bc20481eb01b62c248f543498106019c80b807d0ade2d8c2428e67068f10240f5807d01062d8c76f8b9e868b381c7b542478d4e1b9a0d1c1f7048d05860b081a28683024c09f905682ef05dc3c8433f85da06ba19ecfdb07e10cee069815686570cac3364335983e27d2195c30b1d0e3a82194c5d70ce10c9e6be8009185d0c8e0c48f92864303b4893430384e208b41c1920d0606419a18fc34505b90c762f18b4881d335cc1d9928f01d21d0451f81710c9e48748fa85251bfd09b6138856f070608b42f685f71cf6437434991d8849b1024136411f84d6047a03cc07911e5043e1338575206a093400b81c30686043c49d8f2502b50c6e2e685e117490c6601b8b46862b00dc61142f185e21bc2189c037189d0c3e14482671ed236a416684e9074e0ecc71a85bb082e19bc35c430d811e048405643098b8e173c5ed407384ce01ca182c289203d0a1e7038e76830f0534176833e80e7061c6838287002601cc03791d902d2418a140c28121350bee616820318650bde2178c2a85eb30f40ba8dba81bb160416d80dc85330a6462642e382823f8a152c3ed05490b7e3ca803a821b043461842d98af607aa16bc77b04e62fb216ac03718950b4e01b8be2858b06fc08142c184e632a215fc27319e90ae63458a950a750ade2eb85e11b250ab61328f8c855703b49388f6c855314547ec42a5885e0f3214fc2a513b9054e009803102a607b214cc0091b6d0a560048dc683070c5418781831de1037620d856f1cf60372140c5b503b109f65b18efb16a109b62b7900e84b3002462c4251873e0e8c01d424f8bb64912125cc1b006e3512123cf5b136109165fa8adb1999089e61e80371afd087662f8adb1b8d07966108adb1ab1070620b81e5038103c600580f0842f0b8421880e50151070620b8e7b08ea0702109c05521b1016602c800716f6084c01b807d1815084e02c800716f6021c688421184ce28ea04bce2d2595003e0078096841f003c7ea40df801e037a07ac00f01e908360078ac08413003c8d54207801e3402101c00f1605010e007804283fb003c84041fb801e48da0fcc00f1e3507de0078ed683e3003c88641eb801e42f20f2c00f08ed077e0078e1a83b3003c71341d5801e37da0e0c00f080d06960078e00803b003c00e419d8d6219ca00cc6ab09ad001e0038019033a2b4c0ea419d8b02028a00cc059000e006408c9105023200645bc858115b62cd45ba8e290e961d5c25385151c6a105c1f88b7e8233171c5c2407b801e08b40df8f1723560e1200cc58100f5001e02c800716f207540ce4007800e016400c811903b644145528537045a00dc138807d182a2cb40158f391f2a13b43ac874d0919046605181192062065208cc0871a3646dc2e6812a8033001c02c8b830232016400c81a5220a2e120d2c037166a2d3401381a520522e043029162834b00dc59a8b4d16fa) (ReplayFast.packedGroup 6 0x41e4d280351cc6011a04dc10701d600f401a810f03ba0114774820d084a047404d410f807a142401a80f305de09ac78b4107807a00d4079841304221424099856f008e088c0f381dd14ae047c0ac810f001e40cc0ea8595062e0b74083819c823f06bc0e5820f24d503d600c803d039a0604492815b023e04ac11881dd01e904ae21e853d015e2564485854b0255047e01a803d082615bc023823103aa04744f083e7057a085208ec413006a084420f82dc821707842cc8597048e104c01a82110f32007408590708033006401e81cd0302104c01a82110ade284406981951e52079c557811e81a70ed47899202803300d401e81cd003207a40f18209008d006601e8035003215bc09981cd0a1207c48a680d302ae3ca40ee8bfd006a006401e81cd03e2104c10881d681a7104c01a821101a6024c3cc81dd03e604720f8c1e703c23ca419d4019807a073420980350422006413582df0b2a07c474942df807a075e87c8ed9023d006601e81cd0a1204cc47b89a501da00642cb8595021e0b1200cc6f100321ba2087c413006a08443cc810e816b02d49254115822a24dc0b5926a839b00d40e6803d05be16740eb84bb04620cbc02342df84d600f215ec1cb1c890ad66bc813d17310ac6818803c8527278400e426d84da29143688a0e84db1b3c3658a0c84af06c481181b884ab01f404380231f7230aa126c03b0106021c5a442158f5a018a108c6472421044e04990330225080e15a82bd056226ba0cad2432471018e0ca806301120ba20f9c1cb1cf60d0c80c41d7807a06fc13581f2839f24244a641cd8ade104c01e858105b639ec08f41cb87360e5c2df41c38d56134437741a3852243443568e8a823b054405c804680db0474036849f13d60d444fe41a1942a0f7c24b86cb142d06360c681a113f20d7450741a186d60d944f3418d937227641b089c28303441401e41519eae4524787411d873a278c036410fa06641c207bc11d16c501960448b98807b3f7481381510a4600f407b8655021e060403280850046301460885c1201a1d5438082b280cb043c0a880f70a4600f459a806514760224133866683030604087803d1405060659d810f80fa054407b8523007a02045c0808316ee17741088b8681ef060404280f7167e043c0a8818d0302148c5a18b371fea1d44716803d01122ce421781352596057c0ff418182a2043c07b8523007a06020c6c10f01ee0544291803d0302021401e81510a4603dc087818116862cdc59f8b41005240343a88e2d026a46ba0c0cc05166a073c608410f81ee00f45018b3a81ef02040a88523007a03dc198807d032a17740af8b8681ef00f407b807d16e903de01e81510a46104c0c080290b020b6c198807d01ee065414e900d16fe29641448267060a1d2c2338d711b521d8434d86d71bf612c4256922f02ba11140874181807a01f45bc4151801600f402c8151012e02246144121810204820a8c03d001609cc02c80970243021459e40978102016201ed027007901965a185dd169100f6090826d007a19542918065012e44ec80b8087020a306417d8bf680cb048401e826d0a46104c5a1809700ca03fa090c26d082600f404b80650a4601f40e1406580ca076204bc26d082600f410185230caa0c1412684d30d160ecc04b86f10602189432b4097849a134c34583b303ae1bc40c68625134a3eca01ec03d04da025c03e8121034205440828523027a44ec01182550301068655281a1183a2fec27a81250395068609e8023154a07340c0c18117e9048601e809700fa306c80b8bf9186e0acc37f8e2d090e19e41818c40820b096c12b8c18812f09b401e809700fa00d4082812082a3021c615412182420d3a082c03505be2a940828c1d02a22fa2082c03505be0414181825b0bba3092082d21703422f8a07fc5e11265025e01e826d202e00d416f830300fa30dc60d8be7188204f438b8431012e1bfa01ec03d04da148c01a80ff202e041400685e11711041610a81a30052020c08241a381062e7207fc0ff0f2a438c80b81a3038744f4041893281ff405c85380ff024303b49628341065a3ca207fc1a301fe020c5c440ffa27a3fd43a88e2d01062e743428b50807b09b4187803d0242035413380fe824333bc149403d882615bc73d858105b60a241338f691b5235c416581210606005c0e18e850f62381c0b6803c861f104c2548303060b099c6d48e851ae10c0e1d9829c85bf03b47c08340853b0a2413382cc84db002c00d8305061d006e00d8b3d01062e6a00dc0870035032e531807d1519002e7ee800a80eb08b40a98b2c801701d41ea805901120204042826d00ea0f5402c8081001609cc19885dd03fe0a241338f6901960b3427486d723b238d2136d0271671075e14886ad075226aa090c291074e0b3203ac0752062048403a8e5703ae0a7480b80c90016021c03e85930b020b6c136811f17c909b604381371266093451d84ed04a605220ebc12100ea395c13690170192160416d811f010e01f4615813d069a3abc21a900b1ec21d441a38c2c830b053407684730126454c7988af703090486090800b00ea395c16f412182420a7403a8e5703ae2d8c03a8e5716723b7c1018b9e83af002c03a8e5702420a745d0814303ad0a7603a800b07aa0c0c11683208243002c03a8e570b020b6c13680c9202e))))) (q (q (q (ReplayFast.packedGroup 6 0x372034c0690945047e33e806a822b10bc85f877301e9043e217867d203901ae016805307e201ac8268490818b2a0c3d640198032406a05fcecf017e031207fc455060229b207dc0fb22e903d6233867d090502fe73280be81e300cc0188eda813f027c07a8d9b0bae3662060c07d1859027e04f80f51b3603040788c2d01fe148c65a40ff9b36361c65a8e5f1b1e366c6bd80ff1a9619f40cc878f191d03fe72f8d8f085e00b41e280531c5200a427c874b0e061d5c1ed851501fe336c2348107a03a16143af40ff82822b4402e83f307ee0fe42de82792242057454f40c1973e01f406040f58bb636ec004808318a9027e07a8d15013e03c603380c0814b03c405240f581ea022437540f58012022469140ab8156021403e8037182902ae5c2808106310066055801916b902ae09b8bc702462dc2039c081168100762f1801c8083020c60a401d8082102400e800f0016173c0399025174901ce2e780732186019c005831880e7002c039409b84a61682020c00f0d7e136400e800b0b9e026c01b8d950082346c1dd82510cf2283c35a85711412157c7608f4a8137173c039821b186501ce2e78273122501b661f80811a5100762e7800f001601b401b801c80db003c0058085256d00760428d1a801f178c00e800f0016173c01b8d9c803b173c2f1800f0d7e002c036801d00fe17740398da301be2be4183809b24320534076823b07fa33e484181ae8137096c94b8c94803b003c036800b00e635440058af9081200bc13581bf1e86042c84d831f003901ce01b800e80db002c04d80ab00e6365403680dfa04e2e92055c0731b01026e005807f006e36546a8809b1cae2e9204dc467004604f47dc407f806e3602007d027001d008603e8ba4801f003c2e7800b004230cc0438b46804301f40418ba4801f409c055800b0042037c07f81070136002c35f82a3060e003c2e786bf168e29cc03f80f516ba0b848f5810f0e961d5c1f88bbd07d2039c4f740f5847203d2087d1eb08661b143a587510eae1d8c1f88463177a038c1f48f6a820f17742e78bd481ff173c5d840f5829a0bb439340df801602ac35f82a3060e003c2e78b9481a7099c14040ab801613f42e7897c809314dc1b8402180160084024809b8b9e2f3a024c0210d7e0a8c183800f0016173c024407f9f8e46147d7404997622e545e380290cf210bc49a4021801601f401085cf18ad008635f82a3060e003c27e8049043e008412d8e2e80db096c87a4049849601f45c5400f801e002c0248f4304d639c41c88d6105423c5c84682ff006618cc0fe807f01260bba024c0491b5609c454940498a0a08bc84640199956049c637400f81a6003c204857504d61682007ce570016006400789bd23ae39c2007c019001e0eb41d38049045a48348de8f6e809309c42ce85dd029e01f42fe401984d60062020c5e301fe173c6d140198016167400c90070a1247c200ccf930032002c0d0803b009201041014049801e3e4c00c81a10076002c9068203041614ba020c5291ac1003e72b826b006a002c00791d90b3a48bc1088509159a03cc26a8041045a471c055804501ea0edc1f383891d9e488c08a8f4c808306fc04d400f801e190432181a12379003e135800e807b0fcc1ff400f801647642ce85010a12003c01e80ab020d00f632884d504da00ec01e810f13860abc4d9403d806a444486d87a8801f167428091d900160b44055800f00da0e44166400f83ba08ac6f7822101be00fa005c2b1001e002c024856f008200f42048fed04ea006a024c041007a09d4005800f0092006a08ecf4724dd042e13582c482071024081407980aa01e200cce3b00310346204904e819700bc7f0409583f648e2003c3d5000d01fe3178da480f30f0c7e540758616139a024c049007a010428282711e0a2d9c80181a3008200f45b38505045e43847828e9b0b020b6c03f4049808200f413a811c808300f472b803d2062003c005801b007a395c01e8271001e0104024856f053a1b5c03a90030b72434427482c303dd01d6024829d0016003c02086d70ade1acc20d80cb0092160400782db00821b5c068803d075e0ea41388681226e01d47b785bb00f213a404a9050809300f472b804881eb0eec199804504ad034606882c30b750126024810b0016003c01e8271006e08b48c481f509d21be434c80f4823b002c007829d0035043e153829f1329042e2c082db008200f42b785010a1216540e0803d001e002c02081810b2a042c2b7841b040e0cac359410b9cae006a025c04b123e3dba083c4d50319010601e8e570082012601e800f001640c400d4041801e00f42b7827123b2167473d8501045a0b4403a85bd09d214c449681ed06220fac020804880eb00f4138800f00e903d65dc83711b59003e291800e81a709ac7c4400f8f32003a04dc0f31e524142007c00f081215bc2098035042200f4099902b1ace11c42379137001e00f4204856f04d6168a00cc6f91c9607d2007c03d1cae104c0e6803d0a12041c00c8035042206042b7809b0312284406980f3076e003c07581ad01ea079c52b926a81eb142408380350096104c01a82110086042c8a6400f807a00d406984130422065402381e703ba295c935800f02b225a421e80df202e03d41df80ae81eb237c4ac845d12a5026e0e6803d0a12041c00c809b01e9) (ReplayFast.packedGroup 6 0x94c2ba80d080b701bc6c7842f239e15943a88cdb1c5a05a48978f37191e04e490b805b091501be011858105b600fc0378d8508ce10bc2b28fb919ae04e40b48f37191501be011844900de02bc04983cf0ed205ec3aa80e3012a1c040658d490e2e3232037c58105b600fc01780ed1e96032c114823b01fe01bc0bd809515d60ff482e409587860144233917b239d01be6ca8af9085e027c2b28ce0807f00bc1f4922b02e50066045800100160064043803b00de134c204868b23ba002c01f80950136323c6f19296813717341e18c9123d61d2c3aa87010135025664a928901290066045802f0002002c043803b014e0064037cd7d0b9a360200cc0191b3a17346cc4019804602bc1e787511c5a01bc0b480190b9a3644059ccdd090a324200ccc9500323652037c023015e0f3c3a88e2d0e960f0c21e80510f5a01bc1f59281143e49dc23391af02721ce464a817b1915022e000808b010e00ec05990170b020b6c26982b9029a1a2c05fc07d1d5e4a5c1298f89020902ce005807d0b261734619408b8002021c060808b202d027e07680b28117002c045807d1d5e30ac09c846704a9022e01183c300a2027c03e82f718560f3c2b284670e962fdc39c876101163cda059cf37258a05ac0b38f8a8163094c0ae8eb6807f134c3458a95005e03b48ff8f4b029a2bd40fb83eb15c23fbc0d883ab0762105421191c7007d029e01780ed23fe3d2c0fb83eb2456105481087ad025e08040b78f8b1db61af489980c7017e2bec6f783e6813f01f461940938126365204dccdd1922482c00f85690135025664a871702163542049cc951ec23672045c5ab1db901ae5ae8bcf20862f1a02fc68b081202c4066814880b719d412991d88003027c091800100b6017c68c80810219017e72f8d93021a35fc02f8d89085e01ac66f8129000b119c89580051e8901ae6c98d7f08ce2b440358ffd192501ae01a80ed258a024c05d8f0b1e520cb4059809480bf119c76f8a97024e337c0ae80271e1a024c649405b8002048c050400180d6016c091809f0002022c02f8081014e031461340a78102002461590ad1ca62fdc0538be480bf343c68980090816301c7298c73215a017c8f585c102c2045c0ef408b80b2022c0048d771af211247298c89215a106466a408b80b2044402c8081185630a47298a2d17c900060358123013e0004062809f024601ac000808b01ba04460408c2681bb02042e385d7064a148c193408b8b8e175c68d85230e5500060008fdd02f9000602c8081184e30a409a810f00023eda035c09f0246016c72f806b0116390c06e85d71b210376099867d1cbe01a4217810f0bae4a7c002832719221db405d8e0503a23372045ce5f0116171c2eb8156811704f472f84670cfa022c1f480dd023e014c21e80af112a28844e490e51222160c50e408b82660454472406b9cbe04440358d851af200246158edf07e233643ac80bb0e9a3234057911680d704440e38e5f031e015c01d84670cfa056421e80af00d6022c38587090e463afc2e385d7064e0864119899f103e267440e86e30daa43944c989a10ada0dec35041598cfa119c72f83071cb6052c076811f07e60fe402e83eb05563f8421585fb002200cc018929f15ee3b6c18b876d035e1d840ae81cb0b8e12bc2248d8a80d701ac644827b1aed01ae33e806900d6322a08fc14b01da3ac402e41119cbe056408f811101bb056c61380dd02f9056e00481151831047e72f811f1af231ac6a4411f805a397c233867d023e3b7c8258a9719aa1d640ae876f1e1a4a7c04980ae82b335dc6c281151a8d04460888d78827b397c129825d00ba052c0a082f8821f119c08740c58012175c062817c81c3175c0ac409587d208f202dc1230076027c02d8095027903162918d7c812b03842698b99202e098404a80c504ee272c1f48132812b405c5cc826115ce03842698d770892056c13b80951ff5056e18389d702fa1154180906081c3038409ec0a3173103865cc82610266400415a8d7908ce19f40708d090eea322438080ed051e032c6a241338bae35f202dc00900c604f400481230076027c02d8b3902b62d8c92481331dbe006a0b1c7110f09056e004805b249204cc00d8b3901920c1c06d83d918d61d645c4874d030a47ac757405b80120f0c011826100fa056c5fb812500b61bec90585830291056e13084d302c600d40ad83e9066e272a0b1c14308e6454c13080090192134c183801b08aa4a5c2248eaf13ae061413b415b80fa00242eb8c2e827b048c09e809e82af36442918d94827b00242e385d7027a055c0acc1331741055e03e8d530b2504f609e801b1cce047c59c413d80fa30ac233813d04a904ce291824e8247048c09985db0ad6397c8b341378112020c60441338bb60024091812b1cbe058a078c4d315ea03c47944123813e176c0918db716160b6c04480870106349c5d78c3d22ee339c099924d1b5e112409b8c9f0e32057477185d3052904de90c8e5b07fa49ca099c5e11b81048e2ed812301060a62091c0090bb6048c095c0890cbd048e04f84670012176c091812b01063ff43c78bec8257048c04f80090bb6020c09585d30bc208742918258825707940148467188a10bc2248fb90ba60f3c08b821d0e96017c3ab876107e60fe41eb82a90959049e217834a824700240d940dda2ee)) (q (ReplayFast.packedGroup 6 0x2e545ee8e2907664ab43a582790e0644840ae8283050a06dc02183448037006c3a540718006397c2d3800d0bb201c2067c26521b903362e38bd48197175c2ec8bd68193452c5ad40c7979a175c5e540c5801a175c5c940c1988e01f45de40bf8006409c03140bd8ba6173468b40b78a2641ac80240b3882e42d2058c42f078600a427c8106815f1a2c010409992be0264267814321c6102405b892923b9029e0a6928719c636c2050c4670cfa0f0c21780f521ca160c79a409b885e11a41e1867d025243942c18c34812b051485d805d07ee02f2049c5c70649022e0678b4880f3133c5de80e9177d01c62678b9501d22e5a016c07118be3b1c5f7802d05c6065c6114071a0de2c7c0a0802c80df04a47dc405f9f3e473478b401f810a007a02dc0811a6101461848bd8807f2f7c2e685dd18c500f601e85cd188500f600e8bd6804f2f1c2e68bc28003176400040218aea275200fcc130016305200cc03522b60f942508f7a801f013c59591da8007007c001800f02ea006400590270b9e0084619401f8006009c72f8019003e35fc0868d93007a19e40cc878f192500f672f8d931a9e00a421783cf067217743a88da11c5a148c6c481271b3610bc33c81992596324c09490e319bd009e00c80a1003f176400140198bc6000e0018e5f003205d400f803b004e3104628803f17e212146018aed007900fe0ba8e5b081a00f62ed8c60804f007c041803a803f000c813801909a205d4254801f004e00fc01e8799006a10441f48fd307c60844028403f984e176c17a403d8032000c268803f003e397c038817503d600640ba800309a200fc0388e5f007a176c626403d8bb62fb42428bfe804f007c0018e5f003205d401e8c27004e30aa01ec5e10bb6316200fc01909a2007c3cc80350822084404d803c80a3025423e403d810600f40998d7e807b000c72f8083004e0adc6c8402780060064038811d0f2a02cc2eb8cdf090a324a00fc0031cbe006403884d1007e020c00f80af004e35fc66a8c891af218047fd876d00371d5c00d4027878a134401e8759094e006c0138b271b25009e01385c70b52337c03c8c92807b1dbc3a691171926323463382a5042500b6600848517dd009e64a848519c1007e6bb8d8519ae1214645401b894e3aec1ec4003803205d4126803d0032000c2c082db0016014400d801f0115006e00c8175007a014459c8053202e0f0c06480030016006c016806f0a6e017c204846d155a1a2c570805b0856045c0a68b6316a2023c01391eb01261d2c3a88b890de61c3c0a782331dc9017e5d28175167213442c082db173a10bc02f8b51087a47ac242874b16c61c0c3ab847902da129c1ec85150b5a16bc2228a35194e3dd476886a91d4e15f4809859a80bf438c5b1828b08d23ee4014805e80df002c0454051803205d401e800300fa405c028806f08da1a2c570814d017d01be03e8c2b05ee473c2b2875117ee38b48718eaf242e04e453c82530916306433a8f8880a3002c61985cd185d00f600c8003001605d40438050803f00d4208821109a201ba001c01902ea450c053801f003205d40018eaf173203848f5874b0eae00640ba8b390076134400d84a707b214542228eb5049d007e00c8175014e000c757901723d61d543808261003d000e00c81752286000c00c80a7007613440e980ed02ea032480b803d173a053457a80f103620eac0b88f5b249100f626881d321c603b40ba826100fa30ac5fb814d15ea03c409281b1075600f40b88f5b064d000e00c81752286029c00c90e3051605d433e9017078610bc61a848b0eda1dc43a790c5079e2d8c00184690b061ce2053c01902ea06ca04fc3e11e660a4a04dc3e91fa611f48ad80958d5e0eac2aa86ee807f0504568847902da00fc779407189a2396c07690e302962a2408f83f307ee0fe477781b9036245c41d88171062e3f047b78f5b040208141f583e7097e35b483191030dce17bc2d2406f87d223d48ad844d089614842938edb01ae10fa02dc4d102da257c0a1805b01b206d436b84c480b711b40b6895f23ba00fe06c8e6e807b13c40a440198002409c000800b0032016c01e803b03a62e645d28a5d007e2e74204853b0d16045c0a6814316a22d8c219808f0126017e8db8b88807f2e7c5cc8467007e3ff45a8403f973e29740e980ed00de2ce401f8f4b01b62e6c114817b013e017c02a8b6280df119c0378b631dbe10e45cd406f81da29740e98f3702ba05ac0b38a971eb6239c5cd403d80b60064000800b007a01bc04a85d30812160416d8bdd16ba01c43458433022e050c5b8808f012646dc5ca40958b020b6c0a685d300e329cc29d8bdc807b0064000800b007a01be2e98bb080d711240bd805e807b0064000800b00de0064000800b00b600f42e9806a807b160416d80ed00a247fc7a580cb0aba174c0178a73178e2e541fe8467085e00a4038901d0cea00f2049c02705c224ac05684ed0e1e1d441e9405b80320004005805b01170c6c5d0405b80320004005805a80df174c5e7405b8ba617845ea40518ba6020c5a340198002002c2c0805105b6022c0178019007e021c01d805b15ce35ec6c08d7702f60f14224805f1af21024269868b0a7647740a68cd51912097c05883a080bf0f14233873b0eb21de41eb85ad0959016e2c082db00b6134c15c811700be) (ReplayFast.packedGroup 6 0x1d5c1f880550a46003c4cd8b7080ab03048578bbe8087010c5bf404d81c2098c0a682ed1f25010e2ec8bd1255a171c5c84019802e00645bc80f101d2006600182390b8e17645d88fad1765003e1f48f6b01d608e40a1800f003247242938344802f002400b804d00022b6c02185d700c20154723840b05460c1c02d813100bd016e034805a80c3010c2eb8c8500c2020403b82d480c301dc698405f98f602045f5405b80b60b5202acd370102314a027c4d7087a28ba021c04f0bae015400681150bb2397c19480431bb1015617181bf00bd013e2eb85c70bb2377c0218de0809b005c56d8045009a01b4027404d802e2b6c02680550bae03145a18bc300a6119c0584055802e2b6c022801715fe143456d85d7019603145a1808117020ecc2698af5019210cc1708a2f05e627da026c009018d012e1518003026d005e0048017000200dc06185d70b8e17646e18dc500870ecc13291ca8037175c61d40178bae2eb2004c0610112018400b80430036013400480550012000c03180810096148c049404b950e000c3c085c70bb230cc01d8a91183208cc13485871e3a15ec14d8297016635bc0254061802e006c2ed800300b2148c4c3404d8006018402680890123493402c404d80c2171c0264061800604dc00181111a1d006e00b801b0012000c2eb872a80ab020461540458006018a00dc0170bae176c6be40178086005c048801a8027391c1f9826f1fc608b41718e3100263d6402381a91ddd004e11680131e7207b42838322804b09bc0848fe28037005c0229225004a010c00d805901362a4433e8f0900c20ab404080550489026e11c85c70e7a0204189405d81ca029200dc017008a0094021801b00ba097433e859107da0fbc058405d9daa3b1c33e8239087a10bc13290dd00ba1a543b888af0e9e402c04d8c6480bb017408b848a8037063c02292250035018604082d2808b009400b8043008a018403bc26500ba045c4ae88e480c301dc040806080ef175c16a40618bae34c2022c50d004a2a7400b8043008a018421e842f145e134439b4061823e029c1f54045802e063c0128043003600d47c080a705d61044108850d153a099402e806102820fdc023804509a206ac34a89e9137627141b089da808b0894208803504220a8c1838077008a381c0bb809e80ef104401a821105460c1c56e81b709860e9c22687b0808f0fdc7c082a3060e011c07581a9034e066c163827f0986278403b40a7882200d410882a3060e035a00dc2a30035009600b8043004a02460388e4707ee0fcc7f1826f01223e340704091845a0a8c1838037030605540c880b505a20b2c1c581531eb206940fe80b9037a054203ace4707e609bc7f1822d05460c1c718810907d600d41088f591f0206a40d3819b014e2bbc163839904fd01c671880e080db01c41f54025802e01d40688025006e08e42e3873d00d900962e385d91d8e009415183071942036465140258bb2171c09d843101221dc43868ed505460c1c06e82e1004a02b40478ce901b233aa06ec2390e7a356a068c075244a00dc1518043186e020400d40918862024203ac0170086034403a80370187175c61d80811a4901d6151830700ea00d4208821101ae3e0421e82eb0186175c64e40c3886217642eb8dc5001a1344061407587d60a8c18385c70bae17646e18b071b8a3e84148807511d90346286801705460c1c01b8043160230dc27980811a42006c01a8f8101a2035e076814b15ba0cfa068cd5504ba326417582e104ca26ea066cbb50a46212a00bc01701ea035a00bc0cd002e148c06840d58bda17e428890e0802f03fc066841701ba010c20782a3060e44142bd828902be07e411f86950cfa041411c8e3501f203547b882cf0a4a3be425c84bd075a3d3c00b8286820b0fac57f850d144d033606e8043019a01c4082884a820f03b45268fc0819b03742eb80cd047203fc08280e104c606fc7b990e305ca0b2c0198031050a294c02ac055013504162e38319172a014c33e825d01620fb42c840ff831e0a8c183804314ca006c07080f384c612d47b9404f845a4a8c13187a11e2e4a9c02740dd8b8e2ec40af85d91765010e06e804308160b62021c0f3190a037402180f58bb206ea06ec04301ba171c07a800901fe0106044804081ff346c040832481eb34a40448d8081e7010c07a804301e503d6004806281e72de4078c06301122e8a038c0351c863d643d0807081d300dc4e640dd8086321406bc5c7015501e601a82a3060e08b40798fa515dd010e03c80430a46035a03cc003008600d403c83e91c25029e0de9189254e453203cce5f0bae0332021c00300f2441402140798006010c03c80dd04c603847b98187006217dc87181bf099e029c75984931fd503861318a9281bb123c00140798006010c116920d0022257c009805f845a4a8c131805f0bfe138c7f54071845a4a8c13192a71e2d010e00182a3031e11fc00dc30700b2000c0ba85c70bae1764021807100361d7403c40d984723dc41d992ad09a24a3c0e1828d0c9e2bba03cc15f1bb1006e5d48b3f176a2e345e48e2909a2006a038c4170bb2175c2e381750006397c267807101ae01e40748bb3169238a43a587570f4e129a06bce5f000603460af80ca8087000c0218bc71bae377411c80ce8087000c72f84cf17620c645398bbd17aa))) (q (q (ReplayFast.packedGroup 6 0x173c00b401b8002160416d8106802f000400182730b020b6c13380170472407c11b90dd050a0a0c53b8aee802f0004001826704e6160416d8a6b1fce2f5a006cb97001a08e486e40158002000c139800b176217342e78bad176608e413390dc80130004204800304e6099c04c80af208a0084081868d038a143c00280090b9e29da009c001081209cc2c082db01a602bc53b4011a04e0002007c0010016005a004c003000209cc0058a73000b000400182390b020b6c1338efe800300040088adb000a0a8c001812a800b004456d8001000a003c00280850012004456d800105b6004c00a8b4502622fb2009c009045a071c002801115b600040968015168a09bc72380e50816004c626401581020012004c005010a00140088adb00020024007c08118610026002800900222b6c000800f010207945a28bed005200941568bfe801f004456d800101022d146268e5317d90026002812d0022000421980e505fa0b8404081e4800b006c0088adb0842006c004822d038e004400082db001e3f8c1378e47022e102c00280591a6600d47ac80e3002604c463e4013885e0274805819905fa10f43a886790cf60dac3b18983002a118a002ce3105c6391c2058fe3022e00440008c1f002600c401982d718da00146574033890a3ff423382be8063004456d8001189a33cc1608dd1011e058c8f54013802601d2007c001170629bc004801b05b6003c01880f316b500c6000801b00122e0c0188bbb178a00442178adb168a08b40e3809d23d6066409d8485215610f43a5867916de2f343ab8bdb02da1e5425383b309a225fc5ec8a0b133a0de42e685191d0500c60008a6f045a48945e985cd17b23dc403c400f800229bc0264009803600040088adb00122e0c02c8d0b244a00a4286817f1a7617342ee8d3f1a823214699842f004a1704007815f0129003e0af804e801300240078ec7002210bc72f843d006200a41e787511c5a3b540088029004a10bc0008c6d05c2066434286750cf233d467d84d107660bc44f84031802210bc0008c87033204ec2428ffd0cf2334c2338d75028241546b4400f9cbe00040088d631d8e00a472f8c1f05820f3c17087510e1e0c3476a8cf28013000400882db14de2e4c0148009178a003c5ad80ed004a2dbc09f8fa71e6e0d049628f8505da2bec17382d1059e0904089402588d201ba007c011005210bc1e787511c5a1c3c00082e1033204ec24286850cf202a45b78bcd17b6038c0b684d11f6500260008b9314de00245ad80ed029a273c176805117b6177481f8bd280130044014800115b62d1453782db086647ac170874b0ea21d5c387830d16de050c0128bcd07e22eec0078bd30b9a17745ec8bdb08260022012c143099e257c0b6808d238606c200dc00100063462008c00100222ebc043800100222ebc03e82268023000400882a30006459a008c001044e45940008d7f002208e400d873d1b8d006e0008d7f002248946d782391cbe36dc113805316160b6c0358dbb1daa3b1c84f82651f7a0fcc1688f4f008d00460008d7f002200d400d8fe304de3d640d38f928037000472f8db7002235fc01a8f811b82089c58582db1ab2006c6e38413004a327c21e833505d604ec17085dd127227c46e48141033e1344673897902ca36ea012cf811cb603b40a58f2907f20bb40d79057044a072c867401b800217346e04011800235fc0008e5f1b6e0fac012811f1ab2039c64f843d066a0aea000c0010022006c051800103b6004200dc2430005004600880870001006620a80fa802300040428011003200b400d8003006e148c2e38c3e805b343c01b8c08803700440018037003500261d9800909a6488200cc01100b2000c01b85c7187e0064001803705124ab42ec8c408033004400080570bae17f2008c07d000100261448d711f561ab43d840018012004400040178106346a008c011002e0a8c183813101c1005e00b801100324894018802d00b208e402185c700aa2a4401940558e7a0c52021cc85002100b601b8e5f0472171c019873d005900ce39e8312806300dc11c85c70e7a30fa00cc017002200649128071012d00660048011002e489400c85c70062025c02992251cbe00cc0218115244a08e439e8dcc808702846ae403398d6397c02982390e7a02846b24031a44a025c11c80190b8e397c018819304721cf46b540318e7a374a00cc5c70102489402c85d904721cf40678dca8023006456d8045002200c4040805480630044018801915b6005c0048033166e097401484f914a2063c15183070472043c1e885c7167e17643a98751015607fc38e870f0a460a2402e8121059e092407e83af07522ccc960818b1df500ce040801080630044004801915b601ca008c011002e016429181188023002400b801900860044018803300ab171c88283188067390c02980a1176a0fc476f875916d21d3405d91eb16ad00c600c8adb00622cdc08a8b3e8063005c00c805301422e3463580cc8023002400b8043002e015415183070472171c2ec80e101da05347b989cf002200cc0188bdd14ee3dc40774055802e006456d80550b8e176418c90af1691015600b823900aa03b40a68f29139e004482b83ad0b8e1764167828917b9015600b82390032171c2ec80d500aa2d3c5ae8c6b0a462d5202ac2a3060e2b6c8f5874b1c0a) (ReplayFast.packedGroup 5 0x6c0028037003e2e7c52e8003001a0f0c0098b9b01b605ec5168a3116a22d8c13e8473028e3cc40bc80390055007e00281010001006e008800d000a00dc032400d800a00dc0018091002500160068011000a063c031400d8012007c0028025000209cc00d8009000209cc59f8a51002646dc59b80290b9e0f3c5a487510e1e04d410b8b31002608e4000858105b6099c80f800d05a20a0c1d792c11cb1007e00f8023000210241398009003a02bc5a4401f803e008e05f8000803f0024000827308da173c0454005800a174c00ac0090006301a002c001002600241398a51000a2cd2009c0090002002c00a801318b600dc0018da3011234f2009c015004e004c01b80850006000400580871a35004e0138015001200042c0801f002a0024000800b0026313c0138003004600c46114023801200040058c3f004640343aa87010ea238b42178565180200d42c78c56806b0024000800b21c61c5c5f740138012005400080270b02004c00f4031845a09c486e803e802700c40018013000100c60048001001600fa013c027002a00c4019c089006e000c000800b204e2e12018c027006e0054000800b01bd009e00a80090002002c5a38273000601046194025809600240008c2704e62cea00dc42f167d00562e9801b0022021400a85cd1741006e00a80030179005e0808d14802b002400082730b9a17f2007c0010016000c68d40098102002403380011cae0114007803500123d640008271045a01ec168400f8012000472b806700b201141168271236e49741f58f2720d10026040807d001100361d48285059100260088001001200340058b850ba62ddc11c800e80271024057400f9fa60162006c0090002003413980bd001d0036000800b039100260048001000609cc033858105b6002c2ba82670026005c01e8027076643741668235044a0a1400d800d0b9a2e545e78a730052119c3d88e07085e049c7dc901d177a045c33a8fb523b216744fd80b71bd1003600b80010006099c00e8273002a003200dc00100161d6c5d840178002000c1398267003a08e480f823721ba2ecc26a8bd1179229dc00d84671ffa2d7a00ac001000609cc133858105b6002c01e8027175a2f2c53583b321ba119c2178029059a3ee480e8285022e19d43d8922f22a6073a009c001003a000c139858105b6002c20480af007a29dc009901f083a0a1414183e906890026000800304e6002c0048015002e2e545e38029085e0f3c3a88e2d085e0004005800304e629cc2c082db04ce00845ee85dd17aa407c11b828505060094965831716e2045c23c91528043000400182670b020b6c7f340178b9a)) (q (ReplayFast.packedGroup 3 0x1bec34e9200802b003401b8003000a0004043801680230014042800d006e000c0028009010e00b2006c005010a0044002800d010e0052008c011000a002450184a90026002400080030472099c00e90dd188100460028085000a015c008800d008900460048a8b181230e401085cf188100360248012800b004400f8089000a00dc00180130002160416d80190036001401b800d173a10bc0118b9f0006135c5cd80db00d622948d088b48047007c00680050036022401b8b9d006e00bc86090a102ba03da00fc005006e000c2e98b76801b0004813800d0112001401b8003002600042c082db003e00661f48018803f) (q (ReplayFast.packedGroup 2 0x40058009006e037a004c005001200040058b4704e630ca003c00500120004005807f187d00160028085000a00440068007006e000c02b811a800f00140428005010e00540068013006e000c02c83e91456111420a80070012182400280010b020b6c2ba91b703b233fc23284730b6a170480882b30076) (ReplayFast.packedGroup 1 0x1c0438007000a00cc00382a300060014000800b0081001e003800500120034042800e801b25240094009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31253 : (runProg 6 (evenMask 217) (s31253,get4 s31253 0) p31253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [41, 61] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h40 h44 h56 h66 h68 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u56 (R u40 (R u8 Z2021 8) 40) 56)
  have u38 := (R u56 (R u40 (R u8 Z2027 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2031 8) 40) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4216 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z5691 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),Z7066,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z4512,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨Z1173,Z6114,Z1173,Z1173⟩,⟨Z2348,Z7203,Z2348,Z2348⟩,Z3186⟩,⟨⟨Z643,Z5071,Z643,Z643⟩,⟨(R u91 Z1381 91),(R Z6548 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2574,(R Z7401 u98 98),Z2574,Z2574⟩,Z3380⟩,⟨⟨Z770,(R Z5296 u48 48),Z770,Z770⟩,⟨(R u27 Z1566 27),Z6942,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2753,(R Z7650 u98 98),Z2753,Z2753⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4280,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1016,(R Z5759 u36 36),Z1016,Z1016⟩,⟨(R u121 Z2096 121),Z7092,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z475,(R Z4588 u36 36),Z475,Z475⟩,⟨Z1199,Z6186,Z1199,Z1199⟩,⟨Z2378,(R Z7255 u98 98),Z2378,Z2378⟩,Z3233⟩,⟨⟨(R u30 Z677 30),Z5100,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1398 27),Z6682,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2623,(R Z7447 u98 98),Z2623,Z2623⟩,Z3509⟩,⟨⟨Z809,Z5389,Z809,Z809⟩,⟨(R u30 Z1621 30),Z6978,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2803 u120 120),Z7682,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4364,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u85 Z1070 85),(R Z5841 u48 48),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2168 u98 98),(R Z7136 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z507 u66 66),(R Z4652 u48 48),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1229,(R Z6312 u98 98),Z1229,Z1229⟩,⟨Z2429,Z7301,Z2429,Z2429⟩,Z3265⟩,⟨⟨Z699,Z5135,Z699,Z699⟩,⟨(R Z1473 u21 21),Z6896,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u56 Z2654 56),Z7487,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3613⟩,⟨⟨(R u65 Z866 65),Z5452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1659,Z7022,Z1659,Z1659⟩,⟨(R Z2857 u120 120),(R Z7763 u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4068⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4436,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1115 30),(R Z6064 u98 98),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z7171,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u57 Z3116 57)⟩,⟨⟨Z560,(R Z4959 u48 48),Z560,Z560⟩,⟨(R u30 Z1324 30),Z6390,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u121 Z2516 121),Z7341,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨Z733,(R Z5172 u48 48),Z733,Z733⟩,⟨(R u30 Z1513 30),Z6917,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2694 u120 120),Z7553,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3663⟩,⟨⟨Z916,Z5589,Z916,Z916⟩,⟨Z1813,Z7038,Z1813,Z1813⟩,⟨(R u56 (R u40 Z2878 40) 56),Z7845,(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4232,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R Z5710 u36 36) u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1939 101),(R Z7072 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R Z4528 u48 48),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u85 Z1178 85),(R Z6130 u98 98),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2354 u38 38),(R Z7228 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3196⟩,⟨⟨Z656,(R Z5078 u36 36),Z656,Z656⟩,⟨(R u91 Z1385 91),(R Z6558 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2585,Z7407,Z2585,Z2585⟩,Z3392⟩,⟨⟨Z774,Z5350,Z774,Z774⟩,⟨(R u91 Z1580 91),Z6947,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 Z2764 56),Z7657,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1025 68),(R Z5780 u36 36),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2112,Z7109,Z2112,Z2112⟩,(R u121 Z2976 121)⟩,⟨⟨Z482,Z4600,Z482,Z482⟩,⟨(R u8 Z1207 8),Z6224,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2382,Z7280,Z2382,Z2382⟩,Z3240⟩,⟨⟨(R u30 Z681 30),Z5106,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1403 27),Z6704,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2632,(R Z7451 u98 98),Z2632,Z2632⟩,Z3536⟩,⟨⟨Z816,Z5403,Z816,Z816⟩,⟨Z1641,(R Z6995 u98 98),Z1641,Z1641⟩,⟨(R u56 Z2807 56),Z7686,(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R Z4384 u36 36),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5854,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2175 44),Z7158,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3052⟩,⟨⟨(R u27 Z518 27),(R Z4672 u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1249 u120 120),Z6334,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2433,Z7305,Z2433,Z2433⟩,(R u56 Z3273 56)⟩,⟨⟨Z706,(R Z5151 u36 36),Z706,Z706⟩,⟨(R u30 Z1501 30),Z6900,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2662,Z7506,Z2662,Z2662⟩,Z3620⟩,⟨⟨Z894,(R Z5464 u36 36),Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7026,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2863 56),(R Z7767 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z4088⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4452,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u85 Z1127 85),Z6086,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z2285 37),(R Z7178 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u68 Z593 68),(R Z5022 u48 48),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1353,Z6470,Z1353,Z1353⟩,⟨(R u121 Z2529 121),(R Z7360 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3312 u120 120)⟩,⟨⟨Z752,Z5178,Z752,Z752⟩,⟨(R u30 Z1517 30),Z6926,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2700,Z7558,Z2700,Z2700⟩,Z3726⟩,⟨⟨Z924,Z5602,Z924,Z924⟩,⟨(R u68 Z1854 68),Z7047,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2923 57),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4252,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R Z5737 u48 48),Z985,Z985⟩,⟨(R u101 Z1995 101),Z7078,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z434 65),Z4548,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z6152,Z1183,Z1183⟩,⟨Z2365,Z7234,Z2365,Z2365⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z668 u69 69),Z5083,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),Z6594,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2592 u98 98),Z7425,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3441⟩,⟨⟨(R u8 Z779 8),Z5361,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1590 91),Z6955,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2778 u38 38),Z7674,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4320,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1029 68),(R Z5799 u48 48),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 Z2130 44),Z7115,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z486,Z4616,Z486,Z486⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6280,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R (R Z2406 u39 39) u48 48),Z7286,(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,Z3252⟩,⟨⟨(R u30 Z685 30),Z5110,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1424 91),Z6884,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2644,Z7475,Z2644,Z2644⟩,Z3563⟩,⟨⟨(R Z825 u72 72),(R Z5421 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,(R Z6999 u98 98),Z1651,Z1651⟩,⟨(R u56 Z2815 56),(R Z7739 u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4400,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6032,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2219 u108 108),Z7162,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z544 91),Z4692,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6342,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2471,Z7316,Z2471,Z2471⟩,(R u56 Z3282 56)⟩,⟨⟨Z715,(R Z5156 u36 36),Z715,Z715⟩,⟨(R u30 Z1505 30),Z6905,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2677,Z7510,Z2677,Z2677⟩,Z3637⟩,⟨⟨Z904,(R Z5470 u36 36),Z904,Z904⟩,⟨(R (R Z1735 u36 36) u38 38),Z7030,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2868 56),Z7834,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4472,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1134,Z6094,Z1134,Z1134⟩,⟨(R u101 Z2310 101),Z7188,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u68 Z605 68),Z5057,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1357,Z6480,Z1357,Z1357⟩,⟨Z2553,Z7384,Z2553,Z2553⟩,(R Z3316 u120 120)⟩,⟨⟨Z757,Z5184,Z757,Z757⟩,⟨(R u30 Z1523 30),Z6930,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u101 Z2732 101),Z7563,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3745⟩,⟨⟨(R Z933 u66 66),(R Z5618 u48 48),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7052,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u121 Z2932 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1012 u4 4),Z5752,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1999 101),Z7083,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z450 65),(R Z4568 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1188 85),Z6160,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2371,(R Z7251 u98 98),Z2371,Z2371⟩,(R Z3210 u94 94)⟩,⟨⟨Z672,Z5088,Z672,Z672⟩,⟨Z1394,Z6668,Z1394,Z1394⟩,⟨Z2613,Z7431,Z2613,Z2613⟩,Z3449⟩,⟨⟨(R u8 Z794 8),(R Z5377 u36 36),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1597 91),(R Z6972 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2798,Z7678,Z2798,Z2798⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4344 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1034 68),(R Z5817 u48 48),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2162,(R Z7132 u98 98),Z2162,Z2162⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z498,Z4628,Z498,Z498⟩,⟨(R u56 Z1219 56),Z6296,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2420,Z7293,Z2420,Z2420⟩,Z3260⟩,⟨⟨Z689,Z5118,Z689,Z689⟩,⟨(R u91 Z1428 91),Z6889,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u56 Z2648 56),Z7480,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3575⟩,⟨⟨(R Z829 u72 72),(R Z5436 u48 48),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1655 u94 94),Z7005,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2853 u120 120),(R Z7758 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z4052⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4420,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u30 Z1110 30),Z6044,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u44 Z2226 44),Z7167,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z554 91),Z4724,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6355,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2485 u104 104),Z7337,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3296⟩,⟨⟨(R Z722 u94 94),Z5162,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1509 30),Z6913,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2687,(R Z7528 u98 98),Z2687,Z2687⟩,Z3644⟩,⟨⟨Z910,(R Z5492 u48 48),Z910,Z910⟩,⟨(R (R Z1787 u36 36) u39 39),Z7034,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 (R u40 Z2873 40) 56),Z7839,(R u56 (R u40 Z2873 40) 56),(R u56 (R u40 Z2873 40) 56)⟩,Z4124⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4492,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1148,Z6102,Z1148,Z1148⟩,⟨(R u101 Z2317 101),Z7196,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u30 Z3174 30)⟩,⟨⟨Z621,Z5065,Z621,Z621⟩,⟨(R u27 Z1377 27),Z6488,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2560,Z7395,Z2560,Z2560⟩,Z3341⟩,⟨⟨Z761,Z5238,Z761,Z761⟩,⟨(R u27 Z1559 27),(R Z6936 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2740 101),(R Z7646 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3752⟩,⟨⟨(R u27 Z941 27),(R Z5636 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),(R Z7058 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2936 121),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4220,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z970 91),Z5693,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),Z7067,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4516 u36 36),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u85 Z1175 85),Z6116,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z7205 u98 98),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3187⟩,⟨⟨Z647,Z5074,Z647,Z647⟩,⟨(R u91 Z1382 91),(R Z6552 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2578,Z7402,Z2578,Z2578⟩,Z3382⟩,⟨⟨Z771,Z5318,Z771,Z771⟩,⟨(R u27 Z1570 27),Z6943,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u56 Z2754 56),(R Z7651 u98 98),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4284,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u68 Z1018 68),(R Z5774 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u121 Z2102 121),Z7093,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z478,Z4592,Z478,Z478⟩,⟨Z1201,Z6188,Z1201,Z1201⟩,⟨Z2379,(R Z7256 u98 98),Z2379,Z2379⟩,Z3234⟩,⟨⟨Z678,Z5101,Z678,Z678⟩,⟨(R u27 Z1399 27),Z6692,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2626,(R Z7448 u98 98),Z2626,Z2626⟩,Z3510⟩,⟨⟨Z810,(R Z5390 u48 48),Z810,Z810⟩,⟨(R u30 Z1622 30),Z6979,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2804,Z7683,Z2804,Z2804⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4368,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u85 Z1072 85),(R Z5845 u48 48),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7139,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z509 u66 66),(R Z4656 u48 48),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1232,Z6316,Z1232,Z1232⟩,⟨Z2430,Z7302,Z2430,Z2430⟩,(R u56 Z3266 56)⟩,⟨⟨Z701,Z5136,Z701,Z701⟩,⟨(R u85 Z1487 85),Z6897,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2656,Z7488,Z2656,Z2656⟩,Z3614⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5457 u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7023,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2858,(R Z7764 u98 98),Z2858,Z2858⟩,Z4072⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4440,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z6068,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z7172,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u57 Z3118 57)⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨Z1331,Z6394,Z1331,Z1331⟩,⟨(R u121 Z2519 121),Z7342,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3306⟩,⟨⟨Z737,(R Z5175 u48 48),Z737,Z737⟩,⟨(R u30 Z1514 30),Z6920,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2695 u120 120),Z7554,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3665⟩,⟨⟨Z918,Z5596,Z918,Z918⟩,⟨Z1814,Z7039,Z1814,Z1814⟩,⟨(R u56 (R u40 Z2879 40) 56),Z7846,(R u56 (R u40 Z2879 40) 56),(R u56 (R u40 Z2879 40) 56)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),(R Z5718 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1940 101),Z7073,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4532,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1180,(R Z6132 u98 98),Z1180,Z1180⟩,⟨(R (R Z2355 u38 38) u48 48),Z7229,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3198⟩,⟨⟨Z660,Z5079,Z660,Z660⟩,⟨(R u91 Z1387 91),(R Z6560 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2588 u98 98),Z7408,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3394⟩,⟨⟨Z775,(R Z5356 u48 48),Z775,Z775⟩,⟨(R u91 Z1584 91),(R Z6949 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2766 56),Z7658,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3787⟩⟩,⟨⟨⟨Z88,Z4304,Z88,Z88⟩,⟨Z1026,(R Z5789 u48 48),Z1026,Z1026⟩,⟨Z2117,Z7112,Z2117,Z2117⟩,(R u121 Z2977 121)⟩,⟨⟨Z483,Z4604,Z483,Z483⟩,⟨(R u56 Z1208 56),Z6226,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2401,Z7281,Z2401,Z2401⟩,Z3245⟩,⟨⟨Z682,Z5107,Z682,Z682⟩,⟨(R u91 Z1421 91),Z6706,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2639,(R Z7452 u98 98),Z2639,Z2639⟩,Z3539⟩,⟨⟨Z819,Z5405,Z819,Z819⟩,⟨Z1642,(R Z6996 u98 98),Z1642,Z1642⟩,⟨(R u56 Z2808 56),Z7687,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3874⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4388,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5860,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2207,Z7159,Z2207,Z2207⟩,Z3074⟩,⟨⟨(R u27 Z522 27),Z4676,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6336,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2434,Z7308,Z2434,Z2434⟩,(R u56 Z3275 56)⟩,⟨⟨Z708,(R Z5152 u36 36),Z708,Z708⟩,⟨(R u30 Z1502 30),Z6901,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u56 Z2665 56),Z7507,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3632⟩,⟨⟨Z896,(R (R Z5466 u36 36) u48 48),Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7027,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2864 56),(R Z7768 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z4092⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4460,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1128 85),Z6088,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2291 37),Z7182,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u68 Z596 68),(R Z5029 u48 48),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1354 u94 94),Z6472,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2537,(R Z7361 u98 98),Z2537,Z2537⟩,Z3313⟩,⟨⟨Z753,Z5180,Z753,Z753⟩,⟨(R u30 Z1518 30),Z6927,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u37 Z2703 37),Z7559,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3729⟩,⟨⟨Z927,Z5606,Z927,Z927⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7049,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u57 Z2929 57),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5741,Z989,Z989⟩,⟨(R u101 Z1996 101),Z7079,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z437 65),Z4552,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,Z6154,Z1184,Z1184⟩,⟨Z2366,Z7235,Z2366,Z2366⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z669 u69 69),Z5085,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),Z6660,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2593 u98 98),Z7428,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3443⟩,⟨⟨(R u8 Z785 8),Z5364,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1591 91),Z6956,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2788,Z7675,Z2788,Z2788⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4324,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1031 68),(R Z5800 u48 48),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z2132 44),Z7116,(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z488,Z4620,Z488,Z488⟩,⟨Z1212,Z6284,Z1212,Z1212⟩,⟨Z2414,Z7289,Z2414,Z2414⟩,Z3257⟩,⟨⟨Z686,Z5112,Z686,Z686⟩,⟨(R u91 Z1425 91),Z6885,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2645,Z7476,Z2645,Z2645⟩,Z3564⟩,⟨⟨Z826,(R Z5424 u48 48),Z826,Z826⟩,⟨Z1652,(R Z7000 u98 98),Z1652,Z1652⟩,⟨Z2824,(R Z7740 u98 98),Z2824,Z2824⟩,Z3883⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4404,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,Z6038,Z1095,Z1095⟩,⟨(R Z2220 u108 108),Z7163,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3100⟩,⟨⟨(R u91 Z546 91),Z4700,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6344,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2477,Z7317,Z2477,Z2477⟩,Z3291⟩,⟨⟨(R Z718 u94 94),Z5157,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1506 30),(R Z6907 u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2681,Z7511,Z2681,Z2681⟩,Z3639⟩,⟨⟨Z906,(R Z5472 u36 36),Z906,Z906⟩,⟨(R Z1737 u38 38),Z7031,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u40 Z2869 40) 56),Z7835,(R u56 (R u40 Z2869 40) 56),(R u56 (R u40 Z2869 40) 56)⟩,Z4112⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z4476 u36 36),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1137,Z6096,Z1137,Z1137⟩,⟨(R u101 Z2311 101),Z7190,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨(R u68 Z608 68),Z5059,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1358 u94 94),Z6482,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2554,Z7385,Z2554,Z2554⟩,Z3317⟩,⟨⟨Z758,Z5190,Z758,Z758⟩,⟨Z1553,Z6931,Z1553,Z1553⟩,⟨(R u101 Z2734 101),Z7564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3746⟩,⟨⟨(R Z934 u66 66),Z5619,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1889 101),Z7053,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2933 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1013 u4 4),(R (R Z5754 u36 36) u48 48),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z2000 101),(R Z7085 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z455,(R Z4572 u36 36),Z455,Z455⟩,⟨(R u85 Z1189 85),Z6162,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2374,(R Z7252 u98 98),Z2374,Z2374⟩,Z3211⟩,⟨⟨(R u30 Z674 30),(R Z5092 u36 36),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1395 27),Z6670,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2616,Z7432,Z2616,Z2616⟩,Z3488⟩,⟨⟨Z804,(R Z5379 u36 36),Z804,Z804⟩,⟨(R u91 Z1598 91),Z6973,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2800 u120 120),Z7679,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1035 68),(R Z5820 u48 48),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7133 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z501,Z4640,Z501,Z501⟩,⟨(R u56 (R u8 Z1220 8) 56),Z6302,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2421,Z7295,Z2421,Z2421⟩,Z3262⟩,⟨⟨(R u30 Z690 30),(R Z5128 u36 36),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1429 91),(R Z6891 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2649,Z7483,Z2649,Z2649⟩,Z3577⟩,⟨⟨Z830,Z5437,Z830,Z830⟩,⟨(R Z1656 u94 94),Z7006,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2854 u120 120),(R Z7760 u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z4056⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4424,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1112 30),Z6054,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u44 Z2227 44),Z7168,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3105⟩,⟨⟨(R u91 Z555 91),Z4728,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6364 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7338,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3297⟩,⟨⟨(R Z723 u94 94),Z5163,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1510 30),Z6914,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2688,(R Z7529 u98 98),Z2688,Z2688⟩,Z3645⟩,⟨⟨Z911,Z5497,Z911,Z911⟩,⟨(R (R Z1788 u36 36) u39 39),Z7035,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 (R u40 Z2875 40) 56),Z7840,(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩,Z4128⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4496,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1169 u21 21),Z6104,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2320 101),Z7198,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u30 Z3177 30)⟩,⟨⟨Z639,(R Z5066 u48 48),Z639,Z639⟩,⟨(R u91 Z1378 91),Z6490,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2563,Z7396,Z2563,Z2563⟩,Z3372⟩,⟨⟨Z764,(R Z5251 u48 48),Z764,Z764⟩,⟨(R u27 Z1560 27),Z6937,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7647 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3753⟩,⟨⟨(R u27 Z945 27),Z5641,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),Z7062,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2937 121),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z5695,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z7068,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z4520,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u85 Z1176 85),Z6122,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7211,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3192⟩,⟨⟨Z648,Z5076,Z648,Z648⟩,⟨(R u91 Z1383 91),(R Z6554 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2580,Z7405,Z2580,Z2580⟩,Z3384⟩,⟨⟨Z772,Z5322,Z772,Z772⟩,⟨(R u27 Z1571 27),Z6944,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2755 56),Z7654,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4288 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1021 68),(R Z5776 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u121 Z2106 121),Z7094,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z480,(R Z4593 u48 48),Z480,Z480⟩,⟨Z1202,(R Z6196 u98 98),Z1202,Z1202⟩,⟨Z2380,Z7264,Z2380,Z2380⟩,Z3236⟩,⟨⟨(R u30 Z679 30),Z5103,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1400 27),Z6696,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2627,(R Z7449 u98 98),Z2627,Z2627⟩,Z3512⟩,⟨⟨Z813,(R Z5400 u48 48),Z813,Z813⟩,⟨Z1631,Z6980,Z1631,Z1631⟩,⟨(R Z2805 u120 120),Z7684,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4372,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 Z1073 85),(R Z5850 u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2170,Z7142,Z2170,Z2170⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z510 u66 66),(R Z4664 u48 48),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1238,Z6328,Z1238,Z1238⟩,⟨Z2431,Z7303,Z2431,Z2431⟩,(R u56 Z3269 56)⟩,⟨⟨Z702,(R Z5148 u36 36),Z702,Z702⟩,⟨(R u85 Z1493 85),Z6898,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u56 Z2658 56),(R Z7502 u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3616⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5458,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7024,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2861 56),(R Z7765 u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4444 u48 48),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1124 85),Z6080,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2276,Z7174,Z2276,Z2276⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z578 44),Z4964,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1347,(R Z6454 u98 98),Z1347,Z1347⟩,⟨(R u121 Z2523 121),(R Z7356 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3309⟩,⟨⟨Z739,(R Z5176 u48 48),Z739,Z739⟩,⟨(R u30 Z1515 30),(R Z6922 u98 98),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2698 u120 120),Z7555,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3666⟩,⟨⟨Z920,Z5599,Z920,Z920⟩,⟨Z1815,Z7041,Z1815,Z1815⟩,⟨(R u56 Z2881 56),Z7848,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R Z5735 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),Z7076,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2946⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨Z1181,Z6136,Z1181,Z1181⟩,⟨Z2356,Z7232,Z2356,Z2356⟩,Z3201⟩,⟨⟨(R Z665 u69 69),(R Z5081 u48 48),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),(R Z6562 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2590 u98 98),Z7409,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3415⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨(R u91 Z1585 91),Z6953,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2768 56),Z7659,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4308,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u68 Z1027 68),Z5790,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u44 Z2119 44),Z7113,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z484,Z4612,Z484,Z484⟩,⟨(R u8 Z1209 8),Z6246,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2403 u39 39) u48 48),Z7282,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,Z3246⟩,⟨⟨(R u30 Z683 30),(R Z5108 u48 48),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1422 91),Z6710,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2641,Z7455,Z2641,Z2641⟩,Z3540⟩,⟨⟨Z822,Z5409,Z822,Z822⟩,⟨Z1649,(R Z6997 u98 98),Z1649,Z1649⟩,⟨(R u56 Z2811 56),(R Z7737 u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4392,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5872,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2214,Z7160,Z2214,Z2214⟩,Z3089⟩,⟨⟨(R u27 Z531 27),Z4684,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6338,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2464,(R Z7310 u98 98),Z2464,Z2464⟩,Z3277⟩,⟨⟨Z710,(R Z5154 u36 36),Z710,Z710⟩,⟨(R u30 Z1503 30),Z6902,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2675,Z7508,Z2675,Z2675⟩,Z3633⟩,⟨⟨Z898,(R Z5467 u36 36),Z898,Z898⟩,⟨(R (R Z1733 u36 36) u38 38),Z7028,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 (R u40 Z2865 40) 56),Z7785,(R u56 (R u40 Z2865 40) 56),(R u56 (R u40 Z2865 40) 56)⟩,(R Z4096 u48 48)⟩⟩,⟨⟨⟨(R Z326 u39 39),Z4464,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u85 Z1131 85),Z6090,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2304 101),Z7185,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u68 Z602 68),Z5030,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1355 u94 94),Z6474,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2541,Z7369,Z2541,Z2541⟩,(R Z3314 u120 120)⟩,⟨⟨Z754,Z5181,Z754,Z754⟩,⟨(R u30 Z1519 30),Z6928,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u37 Z2708 37),Z7561,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3742⟩,⟨⟨(R Z930 u66 66),(R Z5608 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1885 37),Z7050,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2930 121),(R Z4164 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z5750,Z1002,Z1002⟩,⟨(R u101 Z1997 101),Z7080,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z441 65),(R Z4555 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1186 85),Z6156,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2367,Z7236,Z2367,Z2367⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z670 u69 69),Z5086,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),Z6662,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,Z7429,Z2594,Z2594⟩,Z3445⟩,⟨⟨(R u8 Z788 8),(R Z5366 u48 48),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1592 91),Z6957,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2796,Z7676,Z2796,Z2796⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4328,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1032 68),(R Z5801 u48 48),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2135,Z7117,Z2135,Z2135⟩,(R u121 Z2982 121)⟩,⟨⟨Z491,(R Z4621 u48 48),Z491,Z491⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6286,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2417,Z7290,Z2417,Z2417⟩,Z3258⟩,⟨⟨(R u30 Z687 30),Z5113,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1426 91),Z6886,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2646,Z7477,Z2646,Z2646⟩,Z3568⟩,⟨⟨(R Z827 u72 72),Z5431,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1653 u94 94),Z7003,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2845,(R Z7755 u98 98),Z2845,Z2845⟩,Z3884⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4412,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1106 30),Z6040,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2221 u108 108),Z7164,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z548 91),Z4704,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6353,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7333 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3293⟩,⟨⟨(R Z720 u94 94),(R Z5158 u48 48),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1507 30),Z6908,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2682,(R Z7525 u98 98),Z2682,Z2682⟩,Z3641⟩,⟨⟨Z908,(R Z5474 u48 48),Z908,Z908⟩,⟨Z1765,Z7032,Z1765,Z1765⟩,⟨(R u56 Z2870 56),Z7836,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4480,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1140,Z6098,Z1140,Z1140⟩,⟨(R u101 Z2313 101),(R Z7192 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨(R Z614 u108 108),(R Z5063 u36 36),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1364 27),Z6484,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2557,Z7389,Z2557,Z2557⟩,Z3321⟩,⟨⟨Z759,Z5191,Z759,Z759⟩,⟨(R u27 Z1554 27),Z6932,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7565,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3749⟩,⟨⟨(R Z935 u66 66),Z5623,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1890 101),Z7054,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2934 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4277,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1014 u4 4),(R Z5755 u36 36),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z2009 u104 104),Z7089,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2954 57)⟩,⟨⟨Z459,(R Z4580 u36 36),Z459,Z459⟩,⟨(R u85 Z1190 85),Z6164,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2376,(R Z7253 u98 98),Z2376,Z2376⟩,Z3219⟩,⟨⟨Z675,(R Z5095 u48 48),Z675,Z675⟩,⟨(R u27 Z1396 27),Z6672,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2618,Z7433,Z2618,Z2618⟩,Z3495⟩,⟨⟨Z806,(R Z5383 u48 48),Z806,Z806⟩,⟨Z1606,Z6976,Z1606,Z1606⟩,⟨(R Z2801 u120 120),Z7680,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R Z5821 u48 48),Z1037,Z1037⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7134 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z504,Z4644,Z504,Z504⟩,⟨(R u56 (R u8 Z1221 8) 56),Z6304,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2424,(R Z7297 u98 98),Z2424,Z2424⟩,Z3263⟩,⟨⟨(R u30 Z691 30),(R Z5131 u48 48),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1430 91),Z6892,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2651,Z7484,Z2651,Z2651⟩,Z3589⟩,⟨⟨(R u65 Z859 65),Z5441,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1657,Z7007,Z1657,Z1657⟩,⟨(R Z2855 u120 120),(R Z7761 u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z4060⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4428,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u30 Z1113 30),Z6056,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u44 Z2233 44),Z7169,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z557 91),Z4732,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6386,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7339,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3300⟩,⟨⟨Z724,(R Z5165 u48 48),Z724,Z724⟩,⟨(R u30 Z1511 30),Z6915,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2689,Z7533,Z2689,Z2689⟩,Z3647⟩,⟨⟨Z913,(R Z5535 u48 48),Z913,Z913⟩,⟨Z1797,Z7036,Z1797,Z1797⟩,⟨(R u56 (R u40 Z2876 40) 56),Z7842,(R u56 (R u40 Z2876 40) 56),(R u56 (R u40 Z2876 40) 56)⟩,Z4132⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4504,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R Z1170 u21 21),Z6110,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2322 101),Z7199,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u30 Z3178 30)⟩,⟨⟨Z640,Z5067,Z640,Z640⟩,⟨(R u91 Z1379 91),Z6492,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2568,Z7397,Z2568,Z2568⟩,Z3375⟩,⟨⟨Z765,(R Z5272 u36 36),Z765,Z765⟩,⟨(R u27 Z1564 27),Z6940,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7648 u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3754⟩,⟨⟨(R u27 Z954 27),Z5661,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),Z7064,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2938 121),Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4228 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z5700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7070,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4524,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u85 Z1177 85),Z6124,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7212,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3195⟩,⟨⟨Z650,Z5077,Z650,Z650⟩,⟨(R u91 Z1384 91),(R Z6556 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,Z7406,Z2582,Z2582⟩,Z3386⟩,⟨⟨Z773,(R Z5333 u48 48),Z773,Z773⟩,⟨(R u27 Z1572 27),Z6945,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2758,Z7655,Z2758,Z2758⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1022,(R Z5777 u36 36),Z1022,Z1022⟩,⟨(R u121 Z2109 121),(R Z7108 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z481,(R Z4596 u48 48),Z481,Z481⟩,⟨Z1203,Z6222,Z1203,Z1203⟩,⟨Z2381,Z7279,Z2381,Z2381⟩,Z3239⟩,⟨⟨Z680,(R Z5105 u36 36),Z680,Z680⟩,⟨(R u27 Z1401 27),Z6702,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2630,(R Z7450 u98 98),Z2630,Z2630⟩,Z3515⟩,⟨⟨Z815,(R Z5401 u48 48),Z815,Z815⟩,⟨Z1640,Z6981,Z1640,Z1640⟩,⟨Z2806,Z7685,Z2806,Z2806⟩,Z3866⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4380,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 Z1083 85),(R Z5851 u48 48),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u44 Z2172 44),Z7143,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z511 u66 66),(R Z4668 u48 48),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1248 u72 72),Z6332,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2432,Z7304,Z2432,Z2432⟩,Z3271⟩,⟨⟨Z704,(R (R Z5150 u36 36) u48 48),Z704,Z704⟩,⟨(R Z1496 u94 94),Z6899,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u56 Z2660 56),Z7503,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3619⟩,⟨⟨Z883,Z5462,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7025,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 (R u40 Z2862 40) 56),(R Z7766 u98 98),(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R u85 Z1125 85),Z6084,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z2278 37),Z7176,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3136 121)⟩,⟨⟨Z592,Z4988,Z592,Z592⟩,⟨Z1349,(R Z6456 u98 98),Z1349,Z1349⟩,⟨(R u121 Z2525 121),(R Z7359 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3311 u120 120)⟩,⟨⟨Z751,(R Z5177 u48 48),Z751,Z751⟩,⟨(R u30 Z1516 30),Z6923,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2699 u120 120),Z7557,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3725⟩,⟨⟨Z922,(R Z5601 u48 48),Z922,Z922⟩,⟨Z1817,(R Z7043 u98 98),Z1817,Z1817⟩,⟨(R u57 Z2915 57),Z7849,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),(R Z5736 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1957 u98 98) u104 104),Z7077,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z411 1),Z4544,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1182,Z6148,Z1182,Z1182⟩,⟨Z2362,Z7233,Z2362,Z2362⟩,Z3205⟩,⟨⟨(R Z666 u69 69),Z5082,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),(R Z6564 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u98 98),(R Z7424 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3417⟩,⟨⟨Z777,Z5358,Z777,Z777⟩,⟨(R u91 Z1586 91),Z6954,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z7673,Z2771,Z2771⟩,Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4312,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1028,(R Z5796 u48 48),Z1028,Z1028⟩,⟨(R u44 Z2128 44),Z7114,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z485,Z4613,Z485,Z485⟩,⟨(R u56 Z1210 56),(R Z6256 u98 98),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2404 u39 39) u48 48),Z7284,(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,Z3247⟩,⟨⟨Z684,Z5109,Z684,Z684⟩,⟨(R u91 Z1423 91),Z6712,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2642,Z7458,Z2642,Z2642⟩,Z3543⟩,⟨⟨(R Z824 u72 72),Z5420,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,(R Z6998 u98 98),Z1650,Z1650⟩,⟨(R u56 Z2813 56),(R Z7738 u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R Z4396 u48 48),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6030,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z2217 u108 108),Z7161,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3096⟩,⟨⟨(R u91 Z541 91),Z4688,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6340,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2465,Z7314,Z2465,Z2465⟩,(R u56 Z3279 56)⟩,⟨⟨Z712,(R Z5155 u36 36),Z712,Z712⟩,⟨(R u30 Z1504 30),Z6903,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2676,Z7509,Z2676,Z2676⟩,Z3635⟩,⟨⟨Z901,(R Z5468 u36 36),Z901,Z901⟩,⟨(R (R Z1734 u36 36) u38 38),Z7029,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 (R u40 Z2867 40) 56),Z7786,(R u56 (R u40 Z2867 40) 56),(R u56 (R u40 Z2867 40) 56)⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4468,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1133,Z6092,Z1133,Z1133⟩,⟨(R u101 Z2307 101),Z7186,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z603,(R Z5039 u48 48),Z603,Z603⟩,⟨(R Z1356 u94 94),Z6478,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2547,Z7383,Z2547,Z2547⟩,(R Z3315 u120 120)⟩,⟨⟨Z755,Z5182,Z755,Z755⟩,⟨(R u30 Z1520 30),Z6929,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u101 Z2729 101),Z7562,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3743⟩,⟨⟨(R Z932 u66 66),(R Z5616 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1887 37),Z7051,(R u37 Z1887 37),(R u37 Z1887 37)⟩,(R u121 Z2931 121),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1011,Z5751,Z1011,Z1011⟩,⟨(R u101 Z1998 101),Z7081,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4564 u36 36) u48 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1187 85),Z6158,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2368,Z7237,Z2368,Z2368⟩,(R Z3209 u94 94)⟩,⟨⟨Z671,Z5087,Z671,Z671⟩,⟨(R u91 Z1393 91),Z6666,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2600,Z7430,Z2600,Z2600⟩,Z3446⟩,⟨⟨(R u8 Z791 8),(R Z5376 u36 36),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1596 91),Z6958,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,Z7677,Z2797,Z2797⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4332 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1033,Z5805,Z1033,Z1033⟩,⟨Z2150,(R Z7131 u98 98),Z2150,Z2150⟩,Z2998⟩,⟨⟨Z497,(R Z4624 u48 48),Z497,Z497⟩,⟨(R u8 Z1218 8),Z6288,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2418,Z7292,Z2418,Z2418⟩,Z3259⟩,⟨⟨(R u30 Z688 30),Z5114,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1427 91),Z6887,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2647,Z7479,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R Z828 u72 72),Z5432,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1654 u94 94),Z7004,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2850,(R Z7756 u98 98),Z2850,Z2850⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z4416,Z247,Z247⟩,⟨(R u30 Z1109 30),Z6042,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2222,Z7165,Z2222,Z2222⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z550 91),Z4708,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6354,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7334,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3294⟩,⟨⟨(R Z721 u94 94),Z5159,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1508 30),Z6911,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2683,(R Z7527 u98 98),Z2683,Z2683⟩,Z3642⟩,⟨⟨Z909,(R Z5481 u48 48),Z909,Z909⟩,⟨(R (R Z1786 u36 36) u39 39),Z7033,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 (R u40 Z2871 40) 56),Z7838,(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩,Z4120⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4488 u48 48),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1147 u94 94),Z6100,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z2316 101),Z7193,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u30 Z3173 30)⟩,⟨⟨Z618,Z5064,Z618,Z618⟩,⟨(R u27 Z1371 27),Z6486,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2558,Z7394,Z2558,Z2558⟩,Z3339⟩,⟨⟨Z760,Z5192,Z760,Z760⟩,⟨(R u27 Z1558 27),Z6934,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2738 101),(R Z7643 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3750⟩,⟨⟨Z936,(R Z5632 u48 48),Z936,Z936⟩,⟨(R u101 Z1891 101),Z7056,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4279,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u4 4),(R Z5756 u36 36),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u121 Z2093 121),Z7091,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z471,(R Z4584 u36 36),Z471,Z471⟩,⟨Z1193,Z6168,Z1193,Z1193⟩,⟨Z2377,(R Z7254 u98 98),Z2377,Z2377⟩,Z3232⟩,⟨⟨Z676,Z5096,Z676,Z676⟩,⟨(R u27 Z1397 27),Z6680,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2621,(R Z7444 u98 98),Z2621,Z2621⟩,Z3508⟩,⟨⟨Z807,Z5388,Z807,Z807⟩,⟨(R u30 Z1620 30),Z6977,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2802 u120 120),Z7681,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),Z5825,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7135 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z506 u66 66),Z4648,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1228,(R Z6310 u98 98),Z1228,Z1228⟩,⟨Z2427,Z7298,Z2427,Z2427⟩,Z3264⟩,⟨⟨Z698,Z5132,Z698,Z698⟩,⟨Z1447,Z6895,Z1447,Z1447⟩,⟨(R u56 Z2652 56),Z7486,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3603⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5443,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1658 u94 94),Z7008,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2856 u120 120),(R Z7762 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z4064⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z4432 u36 36),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1114,(R Z6062 u98 98),Z1114,Z1114⟩,⟨(R u44 Z2239 44),Z7170,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z558 91),Z4912,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z6388,Z1307,Z1307⟩,⟨(R u57 Z2490 57),Z7340,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩,⟨⟨Z728,Z5171,Z728,Z728⟩,⟨(R u30 Z1512 30),Z6916,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2693,Z7535,Z2693,Z2693⟩,Z3661⟩,⟨⟨Z914,Z5587,Z914,Z914⟩,⟨Z1799,Z7037,Z1799,Z1799⟩,⟨(R u56 Z2877 56),Z7844,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z4136⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4508,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1172 u21 21),Z6112,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2329,Z7200,Z2329,Z2329⟩,Z3179⟩,⟨⟨Z642,Z5070,Z642,Z642⟩,⟨(R u91 Z1380 91),(R Z6536 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2571,Z7399,Z2571,Z2571⟩,Z3376⟩,⟨⟨Z768,(R Z5278 u48 48),Z768,Z768⟩,⟨(R u27 Z1565 27),Z6941,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7649 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3756⟩,⟨⟨(R u91 Z964 91),(R Z5673 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),Z7065,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2939 121),Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31253 ok31253)
