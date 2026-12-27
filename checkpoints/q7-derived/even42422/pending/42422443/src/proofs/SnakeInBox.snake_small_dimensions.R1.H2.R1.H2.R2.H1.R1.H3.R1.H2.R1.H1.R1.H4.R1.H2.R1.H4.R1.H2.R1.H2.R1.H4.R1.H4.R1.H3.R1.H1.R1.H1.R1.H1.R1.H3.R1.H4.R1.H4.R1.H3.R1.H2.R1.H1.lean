import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s42892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 1071960072789655584) (lf 57349)) (node (lf 11745435815) (lf 774711505085333528) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 130853897240686) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1188963496369373188) (lf 3424627) (lf 1062952874743267388) (lf 1188963496369373188)) (node (lf 1532083) (lf 1144008873822109724) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 1144037464077221984) (lf 8120885273) (lf 8120885273)) (node (lf 2056419) (lf 8117459179931387346952) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 94569275416616) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 1144024267119116318) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 1062947927477813256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419804) (lf 8781532961585907662860) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915343) (lf 1135012668542779456) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543137) (lf 1116994973712973882) (lf 4362543137) (lf 4362543137)) (node (lf 15369543845) (lf 891811142845382682) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 990869991937769486) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3342663) (lf 120954869743648) (lf 1204359)) (node (lf 11342766217) (lf 9371810764144247308312) (lf 11342766217) (lf 11342766217)) (node (lf 16040714383) (lf 8265006138411358617658) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 6936615357632695353352) (lf 1957999) (lf 1957999))) (node (node (lf 17985282052) (lf 3539325) (lf 1071964472044535876) (lf 17985282052)) (node (lf 9002857885867424759972) (lf 8855301932278463594524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 8855446079352376918102) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 639588115048153100) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393353) (lf 107214062059566) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187741) (lf 9297942731852075089960) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 76973800161292) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139544861982818492) (lf 1071933685718958092) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 53328528793629) (lf 139651400097918) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 1008922876307046484) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 135805524607008) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293467) (lf 7231862351899992031258) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 8781532974780047196196) (lf 4630814725)) (node (lf 129754989961380) (lf 9150666008041444212760) (lf 129754989961380) (lf 129754989961380)) (node (lf 8043744303020015894674) (lf 1135017070146060352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 8781343808202534502408) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171597) (lf 878294296783290396) (lf 1071977666184069212) (lf 1171597)) (node (lf 9076653869361316282518) (lf 9298239962830412316700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 9372063014101892137072) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 8191048000041778364428) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 878304193596047406) (lf 1286173) (lf 1286173)) (node (lf 7084401006900703232156) (lf 1080973873006903336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313244) (lf 1062947927746248716) (lf 15101313244) (lf 15101313244)) (node (lf 70927023841345) (lf 999877188910317582) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 811043) (lf 1135030260728823904) (lf 811043) (lf 811043)) (node (lf 127008023060679) (lf 6862999539014284247086) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711983273) (lf 135802303545404) (lf 16711983273) (lf 16711983273)) (node (lf 3408169) (lf 8191237158922709663770) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1543626759) (lf 3457383) (lf 8707746011679214305340) (lf 1543626759)) (node (lf 130853629116558) (lf 6420223628153316507676) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 8657969261) (lf 8707601867903835865096) (lf 8657969261) (lf 8657969261))) (node (node (lf 12147957893) (lf 1080949681804935196) (lf 12147957893) (lf 12147957893)) (node (lf 12953526425) (lf 8264925058224903012382) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 806234502379896840) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8117306059743079727116) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 1008901985586118702) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382426180) (lf 891811142040076302) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926084087873) (lf 8707709957593427836942) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 745551) (lf 9298023799943902789678) (lf 745551) (lf 745551)) (node (lf 893035) (lf 1112519963132674118) (lf 893035) (lf 893035)) (node (lf 3473717) (lf 8781713113267584204826) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 999906875724562464) (lf 286727)) (node (lf 15503515811) (lf 109962706747416) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 8264979113515059462196) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 6051162634893771505672) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1188972293469052932) (lf 3375481) (lf 8707755023276515573828) (lf 1188972293469052932)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 1135039060915486832) (lf 8120967193) (lf 8120967193)) (node (lf 1859763) (lf 891787501600555016) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 783720904437121064) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 1071931486091722760) (lf 123710025162959) (lf 123710025162959)) (node (lf 139105067180253) (lf 8707754992490189996044) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014032031887) (lf 116561655914580) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 963875884916981824) (lf 106115624304824) (lf 106115624304824)) (node (lf 134705543946405) (lf 1062934182441615386) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293453) (lf 8781713106670514438158) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3260747) (lf 1071986461069115424) (lf 1335435)) (node (lf 12416524425) (lf 1080973871933161496) (lf 12416524425) (lf 12416524425)) (node (lf 16175079625) (lf 9150449853951027707962) (lf 16175079625) (lf 16175079625)) (node (lf 69826572574767) (lf 8190993954647226564616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907278172292) (lf 3441023) (lf 990900778263347270) (lf 774704907278172292)) (node (lf 1515687) (lf 1008916278163537948) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 8855464099248444571744) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 7305550241306580729868) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738724379) (lf 107215270019136) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399599773) (lf 7084387486198430908456) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 846775145632071692) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 7231817309306648477710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 35736342732825) (lf 1080980471888609364) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953940565910645915652) (lf 1117010366875762774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023753) (lf 882803944261713956) (lf 15504023753) (lf 15504023753)) (node (lf 3359007) (lf 8707601877799440515098) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 8707755005684329529380) (lf 13221568645)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 9298113881832055013440) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 882780298318970888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 878304192388087836) (lf 1071986462277091436) (lf 1204243)) (node (lf 3825639449) (lf 9372080982320913285148) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 806221308240166920) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 738667307118886924) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1008901983371526190) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 9150593959243499175976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 76974404296716) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743073) (lf 6936714440123032567822) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1017911383462019235) (lf 1117018065000661092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486430125394151096454) (lf 9150395804158429397038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16174882985) (lf 999906881429028932) (lf 16174882985) (lf 16174882985)) (node (lf 3195179) (lf 8117459189826991996954) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 8191246184813662093372) (lf 9597689991)) (node (lf 7583686697) (lf 8855193845887406506012) (lf 7583686697) (lf 7583686697)) (node (lf 118211661586583) (lf 9372062987713613070400) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974509) (lf 7305757404690416893960) (lf 1974509) (lf 1974509))) (node (node (lf 14295474309) (lf 1134992877333479452) (lf 14295474309) (lf 14295474309)) (node (lf 16711622809) (lf 7084387480700872769566) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 846775145363636232) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816699) (lf 738667313292935180) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345229) (lf 1116999922454822970) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 1135002775152721966) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382180388) (lf 1112510063769780238) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195139) (lf 8117450176030667472910) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 6198808653873847435288) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 1080973873409556526) (lf 876635) (lf 876635)) (node (lf 1007723) (lf 1062970470351863900) (lf 1007723) (lf 1007723)) (node (lf 3408183) (lf 882795691481792544) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 990900775847247904) (lf 548899)) (node (lf 8486285992611741450374) (lf 1080958478770372632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1827023) (lf 9371810779537410097204) (lf 1827023) (lf 1827023)) (node (lf 132507057823917) (lf 8117197971152999383048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490135177) (lf 3539321) (lf 8707854102468317904964) (lf 13490135177)) (node (lf 103916265447589) (lf 7084387479601361141788) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272664) (lf 1144052857240010876) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389599349) (lf 990866693402886152) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 1008913530189774888) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1026915284315570216) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025097375) (lf 135798813884424) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104664527037) (lf 8707854071681992327180) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122608365592719) (lf 125357748936804) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 1135012670757371968) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 135802839924768) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244303) (lf 846761396367786010) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3178841) (lf 8117414159328276348964) (lf 1597603)) (node (lf 163834346553390) (lf 8265096191712208519192) (lf 163834346553390) (lf 163834346553390)) (node (lf 131956429406408) (lf 1144024268998164538) (lf 131956429406408) (lf 131956429406408)) (node (lf 110621361578709332567638062) (lf 693629111553441800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1216014783430647814) (lf 878307490654584856) (lf 8781713137456840015942) (lf 1216014783430647814)) (node (lf 1466535) (lf 8855392004271011168284) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 9372026976508780085344) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 8781289767206029213708) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426501156891) (lf 123158389948512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472885) (lf 7896071247040891846696) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838175) (lf 891811141905858572) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443678942) (lf 8707556835206096961550) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10625612834976808796184) (lf 1008923977362178134) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026930679425286276) (lf 1117015864433901664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175128745) (lf 1062947929356861476) (lf 16175128745) (lf 16175128745)) (node (lf 3277089) (lf 7305757414586021543962) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3342687) (lf 8781641061171104284708) (lf 1351813)) (node (lf 7449468967) (lf 6862900449926877265948) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 8855446067257749012544) (lf 121510330785989) (lf 121510330785989)) (node (lf 8855513644349823500462) (lf 1062924286098145288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 109961632899100) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 109962706796574) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 1112467182413004808) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 990868890009731084) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 1135014320159031342) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592303) (lf 9298275998224501112872) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 806229005224329230) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 8191093037137563779086) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10773348921001831055364) (lf 1117019164512288870) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 9150422825756193669166) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080990369708572840) (lf 107764153057348) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3326251) (lf 891797397205205018) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 8191345264005464424508) (lf 10134610055)) (node (lf 1369155863667130408) (lf 864785696924631068) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108003719927611542) (lf 1144030867007455316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 8781496930589865377800) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519273106) (lf 783713205909569566) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105016045559963) (lf 8855301933377975222302) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 882780301741817864) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 8191201122429109239820) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 1008905284121002036) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 1071955127135223822) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 882783600880680974) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 7084252369413516525592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 8265096203806836424750) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 120958292590684) (lf 16040943843) (lf 16040943843)) (node (lf 3522871) (lf 1062939679260966944) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 108860241657888) (lf 1204357)) (node (lf 3825541129) (lf 900825488791437336) (lf 3825541129) (lf 3825541129)) (node (lf 16040714439) (lf 8855446060660679245876) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218402152620) (lf 630578723212591112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171595) (lf 3391869) (lf 8781650085962545086532) (lf 1171595)) (node (lf 12685058213) (lf 9297996768450533867548) (lf 12685058213) (lf 12685058213)) (node (lf 8255152219) (lf 9150593983432754987092) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 8781713103371979554824) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910025) (lf 1116999921246863400) (lf 1677910025) (lf 1677910025)) (node (lf 11658900734477227950108) (lf 6641611585233067819048) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202699612319) (lf 1112467182681440268) (lf 140202699612319) (lf 140202699612319)) (node (lf 1139548161054703804) (lf 8781650055176219508748) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459918) (lf 136352864755832) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 131954818515056) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 120954265763872) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 999883785980084250) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 7305793448880598712356) (lf 2483101701)) (node (lf 130304812884133) (lf 8855446045267516456984) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 963880284305670208) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 7305604282303086018568) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745353871) (lf 1080971123154092056) (lf 8781650099156684619868) (lf 11745353871)) (node (lf 2023615) (lf 9150593952646429409308) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 9298240002412830916708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 6936669403027247153164) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 136352529481848) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996946589) (lf 9298023796645367906344) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321697) (lf 990868891822161932) (lf 6510321697) (lf 6510321697)) (node (lf 9408965512754617893054) (lf 846754799298019342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516209176) (lf 1135024766928781398) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12027736550504854511682) (lf 1117024660526923888) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081637) (lf 1062952878165819452) (lf 16712081637) (lf 16712081637)) (node (lf 3195173) (lf 8781496940485470027802) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3457381) (lf 1062939680603734052) (lf 1006706695)) (node (lf 131403384938639) (lf 8264852999531353325596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804037) (lf 8855464081656258527296) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 7231862342004387381256) (lf 1974385) (lf 1974385))) (node (node (lf 14295474323) (lf 963877533110681628) (lf 14295474323) (lf 14295474323)) (node (lf 12416622761) (lf 1080958479173025822) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 98415417753608) (lf 139103053766813) (lf 139103053766813)) (node (lf 8523833435) (lf 76974404141068) (lf 8523833435) (lf 8523833435))) (node (node (lf 10478164998020239958028) (lf 109964250480692) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 837765199745728558) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 1112479277443743758) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889394241) (lf 7231970431693979353102) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517413499043) (lf 1135039056821846128) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646789) (lf 7896071250339426730030) (lf 1646789) (lf 1646789)) (node (lf 1925227) (lf 990900777659367494) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 990876589007536154) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 8707863105269526151228) (lf 13356032135)) (node (lf 167133284139048) (lf 1008900885000749084) (lf 167133284139048) (lf 167133284139048)) (node (lf 8120885333) (lf 1144031966519083094) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1008893187278503966) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1008916278297755678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641437727) (lf 990890333439754248) (lf 52232641437727) (lf 52232641437727)) (node (lf 70926889492541) (lf 7305793435686459179020) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52229017165847) (lf 1080969473014235200) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592289) (lf 954865387127341114) (lf 4362592289) (lf 4362592289)) (node (lf 15906676933) (lf 98416625713178) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 891790800135438350) (lf 3227913) (lf 3227913))) (node (node (lf 3154452519) (lf 774706007527112728) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 9298167915131978907694) (lf 1925339) (lf 1925339)) (node (lf 68727060930667) (lf 135804585246814) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522875) (lf 891816085010481184) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 103362683437088) (lf 155653)) (node (lf 11342766215) (lf 783720903363379224) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 9372026949020989390894) (lf 6375989319) (lf 6375989319)) (node (lf 1639378441399517284) (lf 5239505895649074839560) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1188972292462395396) (lf 3473779) (lf 1071960073998024764) (lf 1188972292462395396)) (node (lf 1466531) (lf 7084333436405832597532) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 1144039663100477540) (lf 8120967253) (lf 8120967253)) (node (lf 2056403) (lf 8191246156226359771144) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 107213927809064) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026781) (lf 8265105202209998159902) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195735) (lf 1112518859460280328) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419772) (lf 882782501369053196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550765582) (lf 1135014321366990912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8657575969) (lf 1135009372222488634) (lf 8657575969) (lf 8657575969)) (node (lf 134706081079493) (lf 990890334647713818) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195149) (lf 8707863079980758712334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1062971565098647584) (lf 1335431)) (node (lf 101716168319113) (lf 954873082366558232) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695945) (lf 8412580091001303466042) (lf 1695945) (lf 1695945)) (node (lf 69826572574827) (lf 7231763262812585050120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 17985404941) (lf 3359103) (lf 8191345269503022563398) (lf 17985404941)) (node (lf 93696104730989123072213014) (lf 9150449837458353291292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 9150593984532266614870) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 6051171644292049518604) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338640520) (lf 107214464712756) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 135799081533452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 693632410088325134) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749209) (lf 963886881576763476) (lf 35736342749209) (lf 35736342749209)) (node (lf 1459221260487139394) (lf 1117009267364134996) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870067985174806694) (lf 130853897093152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326235) (lf 7305649328194964455450) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 882795695508586532) (lf 9463472261)) (node (lf 129753983254668) (lf 9298239960631389061144) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 1144024269400817728) (lf 1744981) (lf 1744981)) (node (lf 140203773485287) (lf 693629117995892744) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1171593) (lf 94568469520412) (lf 8781713150650979549278) (lf 1171593)) (node (lf 1515577) (lf 9372026939125384740892) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9372081028500401651824) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 8707556834106585333772) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 878307492130979886) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 1144024267790204968) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 1112518859728715788) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 1062927584633028622) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11208532131) (lf 1135030264486920288) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044231) (lf 7084360467899201519662) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369576617) (lf 891820490371940420) (lf 15369576617) (lf 15369576617)) (node (lf 3457321) (lf 8707745992987516633114) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3539303) (lf 8781532987974186729532) (lf 4764852231)) (node (lf 130854635823246) (lf 7084306414808068325404) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376054867) (lf 9298239982621621616704) (lf 6376054867) (lf 6376054867)) (node (lf 16175194349) (lf 8781388844198808289288) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295441541) (lf 1080971123422527516) (lf 14295441541) (lf 14295441541)) (node (lf 16711688377) (lf 9297942726354516951070) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 738665113665699848) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8191093036038052151308) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 1144021519816441908) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 1026916384095633454) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382426148) (lf 990869989521514510) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 116061638510497148122693696) (lf 8781496933888400261134) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 99517145063557) (lf 1144050657881211000) (lf 99517145063557) (lf 99517145063557)) (node (lf 876623) (lf 9371810776238875213870) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 108863664685126) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 1062934183045595162) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1062957271447273504) (lf 548871)) (node (lf 11745419399) (lf 954857689203769368) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 8265006135112823734324) (lf 6375989263) (lf 6375989263)) (node (lf 130307900350637) (lf 6936606350433440595976) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268778631) (lf 3408249) (lf 8781541999571487998020) (lf 10268778631)) (node (lf 11363716799950966136882) (lf 6862999529118679597084) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272724) (lf 1144046260170244208) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1728691) (lf 8191345235418162102280) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 109964250382376) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 810742502201393192) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 74775381041160) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 8781541968785162420236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076303) (lf 117661167542358) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953567420) (lf 1008911881190768704) (lf 12953567420) (lf 12953567420)) (node (lf 9003074083391570215076) (lf 135800021843994) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 1062927585975828494) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3293515) (lf 129750962896928) (lf 1597579)) (node (lf 828755251310133384) (lf 1117002668952191000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843401) (lf 9298023806540972556346) (lf 1843401) (lf 1843401)) (node (lf 69826438291503) (lf 8707502788712033533960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3309953) (lf 8707863110767084290118) (lf 1171471)) (node (lf 1515671) (lf 1080973872201596956) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 8855473106447699329120) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 8117206980551277395980) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673615379) (lf 13423181963) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021037) (lf 9297996775047603634216) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 882803942651101196) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711701987074490430) (lf 7305604285601620901902) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53328528777241) (lf 1117009268907638868) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 1144031964640034902) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023721) (lf 1112496871106445348) (lf 15504023721) (lf 15504023721)) (node (lf 3178785) (lf 8781388854094412939290) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3244383) (lf 891802894763343908) (lf 1155205)) (node (lf 385039) (lf 6198817663272125448220) (lf 385039) (lf 385039)) (node (lf 6241820741) (lf 9371900858127027437632) (lf 6241820741) (lf 6241820741)) (node (lf 140203773255855) (lf 891787497707929608) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1237139) (lf 864776899690758172) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 900812295054360606) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 630578722608611336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710259515448) (lf 846753699786391564) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 1035935128356700206) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 98415686975500) (lf 15772459235) (lf 15772459235)) (node (lf 70927023743041) (lf 7231862345302922264590) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1351717) (lf 1135032463510175844) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9297969756748374245422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711753897) (lf 1071964475467087940) (lf 16711753897) (lf 16711753897)) (node (lf 3244331) (lf 8191246166121964421146) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 8707755018878469062716) (lf 10134560903)) (node (lf 7583834159) (lf 783720903631814684) (lf 7583834159) (lf 7583834159)) (node (lf 122609976533143) (lf 9372081002112122585152) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 8117414143935113560072) (lf 958563) (lf 958563))) (node (node (lf 14295670941) (lf 1135014318951071772) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 8264979101420431556638) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 846751504722788360) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846250171) (lf 7231970430594467725324) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832607389) (lf 109964048818240) (lf 14832607389) (lf 14832607389)) (node (lf 12819325103) (lf 1144009974407479342) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 999897533097164814) (lf 15906676963) (lf 15906676963)) (node (lf 3252619) (lf 8191237152325639897102) (lf 3252619) (lf 3252619))) (node (node (lf 6641602578041397330052) (lf 774704908015468568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1486246157188972610) (lf 1117002670428586030) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16040960235) (lf 1112518865097424988) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 891802890870751264) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260741) (lf 999907975236206624) (lf 9518817198302440767492)) (node (lf 1384489) (lf 1116987275789402136) (lf 1384489) (lf 1384489)) (node (lf 1958095) (lf 1008916279774150708) (lf 1958095) (lf 1958095)) (node (lf 139104396091565) (lf 8190984947447971807240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13490266249) (lf 3187075) (lf 8781641078763290329156) (lf 13490266249)) (node (lf 12685090997) (lf 7822257242551085383708) (lf 12685090997) (lf 12685090997)) (node (lf 1794139) (lf 8265105231896812109908) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 8707863076682223829000) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 1026927928699289640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 1080958479844114472) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 639588116323221516) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 8781641047976964751372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 855771350710796430) (lf 126457260564582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1144019870012129344) (lf 565315) (lf 565315)) (node (lf 16040911075) (lf 108863664209952) (lf 16040911075) (lf 16040911075)) (node (lf 3260687) (lf 882790193923620890) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 8191201135623248773156) (lf 7158066364012550996100)) (node (lf 163834346553378) (lf 9150539907251877609496) (lf 163834346553378) (lf 163834346553378)) (node (lf 5839167571) (lf 8855446063959214129210) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332299202606) (lf 6051225685288554807304) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1216014783430770703) (lf 109964250251288) (lf 1062958372301406278) (lf 1216014783430770703)) (node (lf 1466519) (lf 8265105201110486532124) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 9298276029010826690656) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 639588121490604044) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426366930962) (lf 125357413204068) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557073053) (lf 8265006128515753967656) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338081) (lf 1112497969007476748) (lf 6510338081) (lf 6510338081)) (node (lf 1148555360443678910) (lf 8781343811501069385742) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10625756950164884652056) (lf 1080981567642140758) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670170696942895236) (lf 1135030262943416416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999689) (lf 1071955128611618852) (lf 16711999689) (lf 16711999689)) (node (lf 3293473) (lf 8117414153830718210074) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1613957) (lf 3514795) (lf 990882086565675044) (lf 1613957)) (node (lf 7449600047) (lf 7084261378811794538524) (lf 7449600047) (lf 7449600047)) (node (lf 14832804051) (lf 9150593972437638709312) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 1071931485487104008) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537345171) (lf 109964250284060) (lf 10537345171) (lf 10537345171)) (node (lf 8120639529) (lf 963864888861179934) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 806229004821676040) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523849851) (lf 999876089398689804) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 1144009972192886830) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592287) (lf 9372062974519473537064) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 98415820406798) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590849) (lf 8707601871202370748430) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773348927598900822020) (lf 1135033563021803622) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646791) (lf 9297996778346138517550) (lf 1646791) (lf 1646791)) (node (lf 1117019166727536808) (lf 107760730431556) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3178801) (lf 8191345245313766752282) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 8707854098070271393852) (lf 11208351879)) (node (lf 167133283991592) (lf 109962706780188) (lf 167133283991592) (lf 167133283991592)) (node (lf 1108007568553853078) (lf 1008923977697722454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 846751505326768136) (lf 2007267) (lf 2007267))) (node (node (lf 954862087250788484) (lf 878307491057238046) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 138001394393243) (lf 9150449838557864919070) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 1112496869227397128) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889607277) (lf 8707709956493916209164) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18144022454295) (lf 1008913531800387648) (lf 18144022454295) (lf 18144022454295)) (node (lf 17114325167) (lf 1135006073687605300) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681061) (lf 1112519959374577678) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 8117459183229922230286) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 900805697581842456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695883) (lf 8855401021365870575662) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 135804451029084) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 1071946878649925664) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 999920069864292384) (lf 1335429)) (node (lf 10920724715757726105608) (lf 8265006119719660945432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13893165199) (lf 9298167918430513791028) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399415980) (lf 5682236760618164142088) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1269899) (lf 3416479) (lf 999906878006476868) (lf 1269899)) (node (lf 134702859460773) (lf 900825489059872796) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 9298239993616737894484) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 1062924287440945160) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 1135014319756378152) (lf 2214797321) (lf 2214797321)) (node (lf 11658900736126696718364) (lf 7084333443002902364200) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202699579551) (lf 806229005090111500) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054572732) (lf 999876091680899084) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581552427150) (lf 136352865214584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 136352865026168) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 122057803939872) (lf 16040911015) (lf 16040911015)) (node (lf 3162395) (lf 1062934181702795290) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 8117450188125295378468) (lf 4630585349)) (node (lf 130303739076749) (lf 9150593950447406153752) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1008916280579457088) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 8117261021547782684680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892837519) (lf 1116999920173121560) (lf 999920072146010204) (lf 13892837519)) (node (lf 1368215) (lf 9298167905236374257692) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 9372081021903331885156) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 7231817308207136849932) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 138551552737404) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971885) (lf 9371810772940340330536) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010313249) (lf 1112510063635562508) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841401) (lf 882783596853854222) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1335331) (lf 1026943873429831776) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1135039059036438640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175112393) (lf 1112518862949941308) (lf 16175112393) (lf 16175112393)) (node (lf 3227941) (lf 846761400931418138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3539301) (lf 1071946879858491428) (lf 1543577607)) (node (lf 131404458745999) (lf 8855148809891132719132) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482325) (lf 8855473088855513284672) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202605) (lf 7305649318299359805448) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10537345157) (lf 1008892087766876188) (lf 10537345157) (lf 10537345157)) (node (lf 12416622745) (lf 1144008873956327454) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 74774776905736) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 6936714439023520940044) (lf 8523833403) (lf 8523833403))) (node (node (lf 10537361549) (lf 1008913530995081268) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 864786797510000686) (lf 8523341883) (lf 8523341883)) (node (lf 55531981545509) (lf 846775145766289422) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926621089889) (lf 7305757407988951777294) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125905692565667) (lf 1135039060579942512) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 8265006131814288850990) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 999907980940656710) (lf 7449976939) (lf 7449976939)) (node (lf 3326257) (lf 8707863086577828479002) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8781650081564498575420) (lf 7305658333200028598407)) (node (lf 434227) (lf 1080958479038808092) (lf 434227) (lf 434227)) (node (lf 5839167513) (lf 1080987069293920352) (lf 5839167513) (lf 5839167513)) (node (lf 2023651) (lf 8707745983091911983112) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1080950781316562974) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 1080973872335814686) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 1112510063367127048) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 8117450174931155845132) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165839) (lf 1080971125838446656) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362575905) (lf 1008908582655885370) (lf 4362575905) (lf 4362575905)) (node (lf 15906676901) (lf 135800021057562) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 8191345238716696985614) (lf 3260681) (lf 3260681))) (node (node (lf 6912548903) (lf 7084261376612771282968) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 9371954891426951331886) (lf 1794187) (lf 1794187)) (node (lf 68726792478821) (lf 1071986465699643500) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178813) (lf 990895278289027104) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 891820483057057824) (lf 286725)) (node (lf 15503532199) (lf 837764098891923480) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 9298276001523035996206) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441600868452) (lf 5682227753418909384712) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9740061028098481635332) (lf 3539315) (lf 8117459212916736180292) (lf 9740061028098481635332)) (node (lf 1466515) (lf 900815593455075356) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 1144040762612105318) (lf 6510256153) (lf 6510256153)) (node (lf 2056371) (lf 8707754990291166740488) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 878297596123529256) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 8855446048566051340318) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 1071931485487259656) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 8117459182130410602508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268288241696) (lf 109964049088576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079461) (lf 999897533902471194) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244301) (lf 8781650056275731136526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3195211) (lf 1071978764487606304) (lf 1597575)) (node (lf 12416524453) (lf 963880281621315608) (lf 12416524453) (lf 12416524453)) (node (lf 1843407) (lf 8486367067296275890234) (lf 1843407) (lf 1843407)) (node (lf 69826572574823) (lf 7305550239107557474312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 147336437276676) (lf 3383707) (lf 8707854103567829532742) (lf 147336437276676)) (node (lf 1515699) (lf 9298023790048298139676) (lf 1515699) (lf 1515699)) (node (lf 8255135771) (lf 9371954913417183887446) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 6936615359831718608908) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 107214867365946) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 7084360464600666636328) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 806234502648332300) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 6051225688587089690638) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793625) (lf 1008922874092453972) (lf 53328528793625) (lf 53328528793625)) (node (lf 1459212463387459588) (lf 1135023665873649748) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175128805) (lf 12013535264) (lf 16175128805) (lf 16175128805)) (node (lf 3375389) (lf 8117306067439661121562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122437) (lf 3342685) (lf 8117459195324550135844) (lf 1122437)) (node (lf 129754989961356) (lf 9298275989428408090648) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241820755) (lf 8265096213702441074752) (lf 6241820755) (lf 6241820755)) (node (lf 131407411994799) (lf 738665108095631368) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155209) (lf 878297595318222876) (lf 1062971566440939614) (lf 1155209)) (node (lf 4362543157) (lf 9298275991627431346204) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 9372081032898448162936) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 8781343810401557757964) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 109962840858670) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697948) (lf 8265096200508301541416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181475939) (lf 1071955127001006092) (lf 7181475939) (lf 7181475939)) (node (lf 70927023808609) (lf 1071934784021987342) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235063971) (lf 1144037463741677664) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 900818893197967406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712081609) (lf 1112497972765573188) (lf 16712081609) (lf 16712081609)) (node (lf 3522857) (lf 8781532969282489057306) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 882808889648119868) (lf 4764917767)) (node (lf 1071961176664227982) (lf 7822176177757792567324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054855) (lf 9372026958916594040896) (lf 6376054855) (lf 6376054855)) (node (lf 16175194349) (lf 738665114269679624) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295670937) (lf 1116978478823964700) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 9371729702649489375262) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 1112479277041090568) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816747) (lf 8707601870102859120652) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 1080959579624177710) (lf 12953575599) (lf 12953575599)) (node (lf 13134568224772871192612) (lf 990890333842407438) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 116061638501487749844697152) (lf 846754803861651470) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 99517413499013) (lf 1144052856904466556) (lf 99517413499013) (lf 99517413499013)) (node (lf 745539) (lf 954873083842953262) (lf 745539) (lf 745539)) (node (lf 909419) (lf 135802974634054) (lf 909419) (lf 909419)) (node (lf 3522869) (lf 1071941382300352538) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 1071964470836232224) (lf 286739)) (node (lf 15503581351) (lf 963864888458526744) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 8855301945472603127860) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 7231754255613330292744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268778629) (lf 3424633) (lf 891820486949388356) (lf 10268778629)) (node (lf 11363716797751741530148) (lf 7084360458003596869660) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 1135043458961997944) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056518695862450) (lf 8707854069482969071624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977629) (lf 864785697729937448) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 98415418540040) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 891789700623810572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592731) (lf 123158725222496) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953567416) (lf 1080969475228827712) (lf 12953567416) (lf 12953567416)) (node (lf 1892455) (lf 98417296834592) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1071934785230585870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342667) (lf 130850474541088) (lf 1335443)) (node (lf 163831125229602) (lf 1144024266716463128) (lf 163831125229602) (lf 163831125229602)) (node (lf 1974473) (lf 9371810782835944980538) (lf 1974473) (lf 1974473)) (node (lf 110621361578709332567834670) (lf 8781289765007005958152) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1215997190170861574) (lf 878287699444989976) (lf 8781650087062056714310) (lf 1215997190170861574)) (node (lf 2023609) (lf 1144024266984898588) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 9150666047623862812768) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 8190993956846249820172) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404224882845128286226) (lf 13423370412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138605) (lf 900825489865179176) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 1112496869495832588) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824415) (lf 8117261024846317568014) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293661) (lf 1135023663659057236) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276696404162) (lf 1026943871886327904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712081639) (lf 891811143516471332) (lf 16712081639) (lf 16712081639)) (node (lf 3211553) (lf 738675009874329626) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 8191345250811324891172) (lf 11074117765)) (node (lf 909359) (lf 774706007795548188) (lf 909359) (lf 909359)) (node (lf 7852499029) (lf 8855401031261475225664) (lf 7852499029) (lf 7852499029)) (node (lf 9372026984762366017742) (lf 990866690986475528) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 864776894858919964) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 783720903766032414) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 1112466082901360648) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114361) (lf 882782497342226444) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569883) (lf 1080971124630487086) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 76974404853772) (lf 15369789603) (lf 15369789603)) (node (lf 70927023611969) (lf 7305649321597894688782) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 7084387489496965791790) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664420122824) (lf 1112519962998456388) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3260715) (lf 8707755000186771390490) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 8781541995173441486908) (lf 11208302727)) (node (lf 7583834153) (lf 810742501396086812) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568553951430) (lf 1008922878186094676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 8191201120230085984264) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810733705035399300) (lf 1144021518205829148) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4094124059) (lf 900825489194090526) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 882780298319126536) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 7305757406889440149516) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 109964250579008) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325087) (lf 837768498280611892) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 1062947927880466446) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 8707745986390446866446) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113757855906) (lf 6420169582758764707864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695939) (lf 1135017068938100782) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 1071977669606621276) (lf 15906726115) (lf 15906726115)) (node (lf 3473719) (lf 990882084149297184) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1062958370958917664) (lf 1106053)) (node (lf 2751782921) (lf 900815593186639896) (lf 2751782921) (lf 2751782921)) (node (lf 1695887) (lf 1080973873812209716) (lf 1695887) (lf 1695887)) (node (lf 139104127590573) (lf 8707493781512778776584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 990899678751719492) (lf 7379454317793297612932)) (node (lf 12416622757) (lf 7896044218846057807900) (lf 12416622757) (lf 12416622757)) (node (lf 6376104027) (lf 9150548947436481200212) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 8781650052977196253192) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1035935127954047016) (lf 1253401) (lf 1253401)) (node (lf 11658630518499585720348) (lf 1116987276863143976) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202699612375) (lf 806222408020246540) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 990868892426141708) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999886538786652302) (lf 131954818244720) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 116561655726164) (lf 581699) (lf 581699)) (node (lf 15504007367) (lf 120952453488672) (lf 15504007367) (lf 15504007367)) (node (lf 3293455) (lf 891797393312579610) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3227993) (lf 8707709969688055742500) (lf 1089541)) (node (lf 1342130966965370914) (lf 8265105198911463276568) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 102157552558725185994768402) (lf 9298167921729048674362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110621361574202983892762670) (lf 6936669400828223897608) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9961593105864873598982) (lf 954870333587488792) (lf 1071965571556163654) (lf 9961593105864873598982)) (node (lf 1564839) (lf 9371909845535072895004) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 9372063005305799114848) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 693631310576697356) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 131952939196528) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472877) (lf 8855301938875533361192) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 990868890009886732) (lf 70925010329633) (lf 70925010329633)) (node (lf 1148555360443547838) (lf 693632416530776078) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10625756967207516225564) (lf 1080981571400237142) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276495052932) (lf 1144037462198173792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999657) (lf 98417297588260) (lf 16711999657) (lf 16711999657)) (node (lf 3326241) (lf 8191201130125690634266) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 8707863092075386617892) (lf 13221798021)) (node (lf 7449468943) (lf 900806797361922076) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 9298167925027583557696) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762097385646) (lf 74775380885512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147957907) (lf 954848892238331932) (lf 12147957907) (lf 12147957907)) (node (lf 8120639513) (lf 1008900885134966814) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 1112473779482869768) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615723) (lf 1062926485121400844) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1144021519413788718) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 9372080988917983051816) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 135799215751182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 8781388847497343172622) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 95119098552483) (lf 1117024658312331376) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512009) (lf 900825490267832366) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664419893416) (lf 135802840416324) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3211569) (lf 8707854079378573721626) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 8781641074365243818044) (lf 13355835527)) (node (lf 167133284139054) (lf 954857689472204828) (lf 167133284139054) (lf 167133284139054)) (node (lf 9076798001593970114710) (lf 1080981571735781462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519223940) (lf 109961767116830) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 855787295844221082) (lf 9371810767442782191646) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 891811141637423112) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727732019293) (lf 8781496932788888633356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 864793394579767354) (lf 17114325151) (lf 17114325151)) (node (lf 125909316706469) (lf 98415821193230) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178761) (lf 8707754993589701623822) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855876) (lf 8264843990133075312664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 8855446057362144362542) (lf 1794243) (lf 1794243)) (node (lf 1126030764565946594) (lf 1071978769118249054) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391803) (lf 90168543707168) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1062970465587003424) (lf 1597573)) (node (lf 92919941079177) (lf 8855301930079440338968) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 9298239976024551850036) (lf 16040845519) (lf 16040845519)) (node (lf 1135037413930598572) (lf 639585916024897544) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 3441021) (lf 8781713136357328388164) (lf 1155085)) (node (lf 16443220149) (lf 7822284264148849655836) (lf 16443220149) (lf 16443220149)) (node (lf 6376087635) (lf 9372026969911710318676) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 1071931486695702536) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428900450345598984) (lf 1144021519011135528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557187765) (lf 900815594260381736) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 76969236758540) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1139548160517701820) (lf 8781713105571002810380) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022470681) (lf 138551888470140) (lf 18144022470681) (lf 18144022470681)) (node (lf 1728707) (lf 139651399909502) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 135804584968224) (lf 15503777959) (lf 15503777959)) (node (lf 3195163) (lf 1071941381091754010) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3195229) (lf 8191237164420267802660) (lf 2483134469)) (node (lf 130304812884109) (lf 9298167903037351002136) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 1080973874617516096) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 8191047997842755108872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574514024582) (lf 1135014318682636312) (lf 8781713149551467921500) (lf 7600842271574514024582)) (node (lf 2023591) (lf 9371954881531346681884) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 9298240003512342544486) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 7305604284502109274124) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 139651064365182) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 963880282695057448) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838113) (lf 999897532962947084) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 891790796242812942) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 1144046258291196016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175112361) (lf 1071960077420576828) (lf 16175112361) (lf 16175112361)) (node (lf 3309861) (lf 7305793443383040573466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3359079) (lf 8117450201319434911804) (lf 2617319431)) (node (lf 104465350049934) (lf 9371657643955939688476) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443416773) (lf 9298194946625347829824) (lf 16443416773) (lf 16443416773)) (node (lf 7584211053) (lf 8117306057544056471560) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147990681) (lf 1008913529384468508) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 7084333437505344225310) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 135798813097992) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 7231862344203410636812) (lf 17114833147) (lf 17114833147))) (node (node (lf 12684861595) (lf 1080971125033140276) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 109962841129006) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 882803942785318926) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926621089857) (lf 8117414147233648443406) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125906229436579) (lf 1144046259834699888) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 8486367060699206123566) (lf 13490495625) (lf 13490495625)) (node (lf 7315742819) (lf 1062958375723958342) (lf 7315742819) (lf 7315742819)) (node (lf 3375413) (lf 8781650062872800903194) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3359091) (lf 999902479959965756) (lf 1122313)) (node (lf 483379) (lf 1116987276057837596) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 1117015866312949856) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 8781532959386884407304) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 1080971123556745246) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 1117002669354844190) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 999897532694511624) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727329366109) (lf 8191237151226128269324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52231030448159) (lf 1116998270033264704) (lf 52231030448159) (lf 52231030448159)) (node (lf 8657575997) (lf 1026922981165400122) (lf 8657575997) (lf 8657575997)) (node (lf 16443547845) (lf 846775146571595802) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 8707854072781503954958) (lf 3293449) (lf 3293449))) (node (node (lf 6912598055) (lf 900806797093486616) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 9150620984139798331438) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 1112519965682810988) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 999902477677985824) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 990899676335603744) (lf 155655)) (node (lf 11745419427) (lf 864785696656195608) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 7084387492795500675124) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 630578716770140168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1188972293469052934) (lf 3252619) (lf 8191246189211708604484) (lf 1188972293469052934)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 1117024662405972080) (lf 8120868889) (lf 8120868889)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 878304193193394216) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 9372026940224896368670) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195679) (lf 1071955126732570632) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852565098911132447113276) (lf 8191246158425383026700) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218076311) (lf 116561655455828) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115624304824) (lf 954868685662224448) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497435301) (lf 1062934181702950938) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 999877191192526862) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3244363) (lf 122054381387808) (lf 1204363)) (node (lf 11342749833) (lf 1008916277895102488) (lf 11342749833) (lf 11342749833)) (node (lf 1974479) (lf 8855301948771138011194) (lf 1974479) (lf 1974479)) (node (lf 62129856897071) (lf 8117206978352254140424) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11611119757) (lf 3408255) (lf 8781641079862801956934) (lf 11611119757)) (node (lf 1564857) (lf 9371810766343270563868) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 9372026971011221946454) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 7231763265011608305676) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437539397651) (lf 105564660129856) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021045) (lf 9297969753449839362088) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371950412022486253726) (lf 1112479277309526028) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 6936669404126758780942) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293663) (lf 1008922877850550356) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459221259480481796) (lf 1008923975818674262) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16711999717) (lf 16576938016) (lf 16711999717) (lf 16711999717)) (node (lf 3490077) (lf 8191093043734633545754) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 8191246171619522560036) (lf 11074084997)) (node (lf 1062952877763625100) (lf 9372062965723380514840) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5704933445) (lf 8855392024062220468288) (lf 5704933445) (lf 5704933445)) (node (lf 140203773485231) (lf 846751500763136008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9530605704) (lf 878300893853155356) (lf 1071978765695696990) (lf 9530605704)) (node (lf 3825639465) (lf 9372062967922403770396) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 630578718045208584) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 693631317019148300) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 109964250431534) (lf 51129505521691) (lf 51129505521691)) (node (lf 9298023808194401632412) (lf 8855446054063609479208) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181492323) (lf 1112519959240359948) (lf 7181492323) (lf 7181492323)) (node (lf 70927023808577) (lf 78073915768846) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235080355) (lf 1080989267981631588) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 8264952088618760306734) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712081577) (lf 990899682174271556) (lf 16712081577) (lf 16712081577)) (node (lf 3162411) (lf 882790197950447642) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 8117459208518689669180) (lf 4765048839)) (node (lf 4362461225) (lf 8264898035527627112476) (lf 4362461225) (lf 4362461225)) (node (lf 122609976631495) (lf 9298276011418640646208) (lf 122609976631495) (lf 122609976631495)) (node (lf 1974511) (lf 7231970428395444469768) (lf 1974511) (lf 1974511))) (node (node (lf 12147990661) (lf 1116999920441557020) (lf 12147990661) (lf 12147990661)) (node (lf 16711622825) (lf 7084360459103108497438) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 846751500763291656) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816731) (lf 8781388846397831544844) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861581) (lf 109964250529850) (lf 12684861581) (lf 12684861581)) (node (lf 12953575583) (lf 1116988376643207214) (lf 12953575583) (lf 12953575583)) (node (lf 13134604253569890156580) (lf 990869991333789710) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 5829873772398985314328) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 1008916279371497518) (lf 876611) (lf 876611)) (node (lf 876643) (lf 999920075568562268) (lf 876643) (lf 876643)) (node (lf 3359031) (lf 846766893925957664) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 107760730013728) (lf 548883)) (node (lf 15503515783) (lf 1008900884732313624) (lf 15503515783) (lf 15503515783)) (node (lf 1695943) (lf 9150449850652492824628) (lf 1695943) (lf 1695943)) (node (lf 139104396091621) (lf 7305541231908302716936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342651529) (lf 3449251) (lf 8191345268403510935620) (lf 11342651529)) (node (lf 11363716799950764785700) (lf 9297969746852769595420) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691900407449786155032) (lf 1144050658216755320) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2007157) (lf 8781641045777941495816) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 963877533915988008) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 1008900885806055464) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 74775381598216) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527069) (lf 8191345237617185357836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218043535) (lf 123158725681248) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953551032) (lf 1116998272247857216) (lf 12953551032) (lf 12953551032)) (node (lf 13208400242012121219110) (lf 107764152565792) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211535) (lf 738675003700281370) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3162451) (lf 7231970443788607258660) (lf 1597587)) (node (lf 163834346455074) (lf 7896161310237346398232) (lf 163834346455074) (lf 163834346455074)) (node (lf 1974497) (lf 1080973874214862906) (lf 1974497) (lf 1974497)) (node (lf 110620845065368920025317422) (lf 639585922467348488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1216014782356905990) (lf 878294296514854936) (lf 999907977518104646) (lf 1216014782356905990)) (node (lf 1564851) (lf 8265096193911231774748) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 9298240000213807661152) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 8707502790911056789516) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 123156846174304) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557138589) (lf 7822284270745919422504) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051105) (lf 891789696731340812) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 8191048001141289992206) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 1080987067414872160) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175128777) (lf 990890335318802468) (lf 16175128777) (lf 16175128777)) (node (lf 3244321) (lf 7231970438291049119770) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 8707854084876131860516) (lf 13221601413)) (node (lf 3154436111) (lf 6420178592157042720796) (lf 3154436111) (lf 3154436111)) (node (lf 7852433477) (lf 9371909865326282195008) (lf 7852433477) (lf 7852433477)) (node (lf 9372026984762366017710) (lf 999873890375434248) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1728659) (lf 878307490923020316) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 864785697058848798) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 806222407751811080) (lf 123709890978005) (lf 123709890978005)) (node (lf 136905708437688) (lf 891789696731185164) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 33537319477261) (lf 1116999921649516590) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592315) (lf 9298239969427482083368) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 135799082319884) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590897) (lf 8117306060842591354894) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10773132748219717271556) (lf 1080990367493259366) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 8264979110216524578862) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664420122792) (lf 107760730013747) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3309867) (lf 8781541976481743814682) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 891816088902877244) (lf 13355786375)) (node (lf 167130062766120) (lf 837764099160358940) (lf 167130062766120) (lf 167130062766120)) (node (lf 1108007568553951382) (lf 1080980472224153684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 8707709954294892953608) (lf 2023669) (lf 2023669))) (node (node (lf 954848893111255172) (lf 756691608145297438) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 94905178124558541550665754) (lf 8265006123018195828766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 882803942382665736) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 8117414146134136815628) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282651873420) (lf 954870336271843392) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 864790096044884020) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 1112518859862933518) (lf 15369789605) (lf 15369789605)) (node (lf 3514795) (lf 8781532962685419290638) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 6862891440528599253016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794255) (lf 1144024268192858158) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 1112519964609069148) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 999889283538255904) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1071965570347876384) (lf 1138821)) (node (lf 2751766537) (lf 7084387477402337886232) (lf 2751766537) (lf 2751766537)) (node (lf 14966972615) (lf 1144024268595511348) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399416036) (lf 8781280757807751200776) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155211) (lf 3375485) (lf 8707863109667572662340) (lf 1155211)) (node (lf 16443187381) (lf 9150422815860589019164) (lf 16443187381) (lf 16443187381)) (node (lf 6241869907) (lf 8855446078252865290324) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 999873892657643528) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619768329) (lf 1080971124227833896) (lf 18143619768329) (lf 18143619768329)) (node (lf 11658900736126696767516) (lf 1135001675372658728) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 122610245099679) (lf 639588120886624268) (lf 122610245099679) (lf 122610245099679)) (node (lf 1139548161054703836) (lf 8707863078881247084556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999903581552459926) (lf 131954818703472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 117661167353942) (lf 680003) (lf 680003)) (node (lf 15504007335) (lf 120958292295712) (lf 15504007335) (lf 15504007335)) (node (lf 3326223) (lf 990876586591125530) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3277145) (lf 846766898489557028) (lf 872488965)) (node (lf 103915460010125) (lf 9150548914451132366872) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 9298239979323086733370) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 7231817306008113594376) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 8707863122861712195676) (lf 10671480967)) (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 9372081019704308629600) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 6051225687487578062860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 131954482970736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472861) (lf 9150449844055423057960) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 990890333708189708) (lf 8657838173) (lf 8657838173)) (node (lf 1148553160883421374) (lf 738668406630514702) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10625756967207516225560) (lf 1117010368419266646) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 1117018063457157220) (lf 1630279) (lf 1630279)) (node (lf 15503794345) (lf 990895284127760444) (lf 15503794345) (lf 15503794345)) (node (lf 3178789) (lf 8707709964190497603610) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3391845) (lf 999889285820432420) (lf 1105927)) (node (lf 7449468943) (lf 7895918118056491204636) (lf 7449468943) (lf 7449468943)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372022478413690945710) (lf 6936714436824497684488) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295441555) (lf 954870333855924252) (lf 14295441555) (lf 14295441555)) (node (lf 12953526453) (lf 1026915283644481566) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 74770213502984) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 1071933684510359564) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020239958042) (lf 878307492533633076) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 810743601981456430) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 806234502782550030) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 738668412804562958) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 99517145063587) (lf 1117024662070427760) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512009) (lf 7822284274044454305838) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 990900775847247923) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3244337) (lf 8781641055673546145818) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 990895280705208380) (lf 13355901063)) (node (lf 1369155863667130408) (lf 963864888726962204) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6510272597) (lf 1117010368754810966) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 8117450172732132589576) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519273092) (lf 109964250300446) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1126004373065261234) (lf 963880282023968798) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451359) (lf 1112497968739041288) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 846753704350023692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165851) (lf 1035935129564659776) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 109963646435386) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 135799216537614) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8781541969884674048014) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 8855139800492854706200) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 9150593962542034059310) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 122057804218462) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 882808885621522464) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1071977664975962144) (lf 1138823)) (node (lf 11342766245) (lf 9150449835259330035736) (lf 11342766245) (lf 11342766245)) (node (lf 14966972559) (lf 900825491073138746) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399366828) (lf 6051171642093026263048) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 147336437276676) (lf 3473789) (lf 1062957272789778500) (lf 147336437276676)) (node (lf 16443154597) (lf 8265006121918684200988) (lf 16443154597) (lf 16443154597)) (node (lf 8255168603) (lf 9372081013107238862932) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 5682236762817187397644) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 95669055479854) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187757) (lf 9150368779262130241576) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 98415686189068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9335178535360133824700) (lf 1062926486464200716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342749213) (lf 139651399639166) (lf 35736342749213) (lf 35736342749213)) (node (lf 1859779) (lf 963886880033259604) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 129754385448992) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277083) (lf 84670985535514) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 103365704188044) (lf 9371954879332323426328) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430134419) (lf 1117002671636545600) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 8707556831907562078216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722761) (lf 878288799225069596) (lf 1062970466929311836) (lf 9597722761)) (node (lf 2023575) (lf 9150666010240467468316) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 9298276037806919712880) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8117261023746805940236) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 878300895061114926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905906333) (lf 1008916278968844328) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 1112511163147206668) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841377) (lf 990869989521358862) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1144050656337707128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711983305) (lf 103366106546236) (lf 16711983305) (lf 16711983305)) (node (lf 3326245) (lf 8117450182627737239578) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3408231) (lf 8191237177614407335996) (lf 4764803079)) (node (lf 130854635823270) (lf 774711505353768988) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364932) (lf 9371981922920320254016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8657969263) (lf 8191093033839028895752) (lf 8657969263) (lf 8657969263))) (node (node (lf 14295474329) (lf 1026927927893983260) (lf 14295474329) (lf 14295474329)) (node (lf 12953526441) (lf 900815593589293086) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 738665109102297096) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599019) (lf 7305649320498383061004) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345243) (lf 1116999922052169780) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 954858790057574446) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 1112496869630050318) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 8191201123528620867598) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413531813) (lf 1135043454868357240) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646729) (lf 8855301942174068244526) (lf 1646729) (lf 1646729)) (node (lf 8255283307) (lf 1071965574978715718) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 999883788262293530) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 8781713131959281877052) (lf 9740061028098481635332)) (node (lf 1482931) (lf 1135001674567352348) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 1135030264822464608) (lf 6510272537) (lf 6510272537)) (node (lf 2023603) (lf 882780302345797640) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 1116999920575774750) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 1135017067864358942) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 1112511162878771208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915351) (lf 1116999922857476160) (lf 52228882915351) (lf 52228882915351)) (node (lf 70922862567457) (lf 1080966176693944378) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547813) (lf 882803943590625306) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 8781641049076476379150) (lf 3326217) (lf 3326217))) (node (node (lf 11342766243) (lf 8264852997332330070040) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173398139018) (lf 9298194936729743179822) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1639371844329750628) (lf 129754385612908) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309885) (lf 1062952873400696864) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p42892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49760a2920aa4b7155c2ff525990ea1dea92bc3990769495629c84c6a4a70e0c928c42f085630f2927c11b010d49360bb8533023606ca3bcc02507fd02264438779010f02240008086a497112c8cd5249a1ae0b84923c2b7070d49061cc9240a48b14cc5c552438f0e480c0dc524180a60ed291fc667086148f628e86c7021e11c291dc20104bd48e640787ac85ef0a0417b479b8f36224c3d54a5185da29423dac8030f6948de91a83fea3331b1c8cc52358be617c4346523396ea029c548523180ae0202917c37b036948b61228a708fb31e2442787d92457093413a5229849602b28b6d16d0a45489e29b84c4a44b00bc1ff5223822a03ba910c72f0a45487e37182f6a43b0e7c346521b8a66486608d81b890cf22544334b2ba4261802593cb2b06022c9a433c8670c01485e1708386a42b14b426451fb87c647ea909d12d10c9484629981b4a41f0e641ed91caa41b21ac18b87fd90ea1ff2905c2ed062d1e2e401878aa4130a1c08a80eca40f0e0c0da5205823606c2901c8750f6148063ea82748f8f1f1c44987d2a3ff225441e51fd8d8e11c28fdc2ed046147e62538522a3ef1ab438c51f582a613228f9c09b019a1c828f8c0cd096604e28f7c0a7172147b601b80a0a3d71b1c3618526a3d31b1c361851ca3cf00dc041479f90ea1e7a8f2c0490129478e12e8656a3c3475c05051df8dfe055430090e70145477630091db90da210a8ecc285050600ca8ebd0e70c0147562cc83cf0791474e08a81af012a084c13c51d18de218028e7c84f0fb1473611481210129472e0298459075d47260fd90cc90db213c436452585ca048a290c52507de14828adc3f107f2147a4efc63f0c720ffa4eac10b08dd25f6361836f22b51cd6361873485eb0cac371871885430a0419282a105ea01440ec80cd00651fce14087f292f325e44be89df0eae27528e3c1bd21c9471605780810f1b1e344498774a38702848e0c783112a1ddc040482d905a0faa8dfc2dd01d91fce1b682f48d9f1b0436747a58fe622943d28156a37b1e1404191bb910e1de28dcc25d041a19328d8c3fb07e6148c8d8851ca36f1e3c4ccc89510cd261e4cc848311a2037c4c351098d8244228c8c09b013246428dac2e9221146ce1f98431012e026404880c6a363026c04c8367021e064a8d7c61704850bbe13e812505dd46b613e82eea357026c04c91a985560a9c0c94805900a228e45288a2a34f12840c0812ea34b0adc1c651a3a32602828d0c78f101f2254407519f890a02028ced0eb0f01466e1c99195807e465404f5199886e11c28cbc393014246561d291938f16200c40b519186e209748c7c2bb0325463640e88870f21462e2038063014643bc0575189914a1fca8c3c37104b946160a58e30a3071abc07a51818ad61a328bfc199051545f6355860f0e2d45ee1b3838ca2f31a0c38d517386e619428b5c09722d51f961b791728ee31dc43f2428b84f60a2a8bbc6c30dba1cc24ecc0991303025c063497993021d4c3a78978930327643ae89808f8721ec3e15175855209728b9c09b05021ba417e51718c261c72446c88f111945be355871aa2db1b7438c516b8c2609120ccc7df111506560ca82b7033145a60d991678f06459644a87aca2c71a0438b51619ffa457e1768f98a2bb1abc38d48098ee2202243ec3690719218643d88608ee71dcc43e866c8fbf226c3ef515b8dd21cd23f3c7730fce0a8a42ec8a510b9456636e868c8f33166c160476f8ede1e6286ec28121b9455e14086c30dd21a328aac27f054100a604b8029002e07c40f7833b0489454e14c81f0a1bb1ba486e42638dba1cca130c261056a098a8a8ca130906282a8a7c1c304211c8625681388e3b1c84338871ca29b0a0437182faa2971b1c083843708dd452614082f496631ab438f438f966e2cc423c8b2e87170e3c153838aa28f315c658875d196945166308cbf0e8233028a1c8691023221c4085141856a0e2289fc80f112a20ca89ec04f07610f261cd83c8946b28d415b8736a2771b1c31c83ff087a1454373846f056e1cd289cc6710d06117a89bc2e5146f041c0914a358d8611bc3418730946728d45198a3708ee28ea51aca2f146a11e45184a2f88fa120c5175135807a44ce050913184e644be3c188950fa944b644987c6a2570e4c3c0880d074a110c052814109d11dae05087850ed620441d351298f0e449e43a8840a24b0e4c2af8041074d448e10482070ca11f3e355868c8edb1db43e751218bd60ffa0e9c04107260e9c0e9911f902a1ef642787bca23b12bc346511b8cca17ac30c47c9912a1f2288cc063222f09540585115816243a687487c8a22712cc1ff50e5807a4394050511188261942887c6690c314436020821700be020a885c5e5049a08ba884c6a30d9d441e173822aa20b0b841c65103913621fa40cc893103144063dc88950eed43fe32e85fea1fb17842ff50fb85461f7445287e6a1f31f1c4498780a1ef018c05850f586ea1b7487150f3816243c61f1822ea1df1e04876c8930f1943ae449879aa1d322543c750e790da213c3c450e583a21e143ddc8870f75438e36185130e69438606980db0065437e3628205058143761b782fca1b70dbc37482f8a1b3108405e50d785c2048a86ac6c30c92434e10685a2a1a3029c12350cf820e11ba866c5430b1d432e0ea81e10065) (q (ReplayFast.packedGroup 6 0x226c9bcc78f0f06028a9bbc43d0a2a11ba9bac78101494dce02a858724ad4dc61b786e90e7146062bb9180904f158c42c8826a1e343c497a536f87e21862430c8610fd54db687c822ea6d710dc23752f7881a4bda9b4d2e507494c3e987883aa6cf1254263533b892a4cea9b2c81726c71e2c04f536187764d7e1d2935d903220329adc4ff26b3213440f53578d5a1c6a9aac03b26a7204498f5351801202b29a7c04b01e94d3640883a4a6971bb417c4109821204340195349a1da02ba9a3c79f0f2602ba9a2c49309ca110c1d253438dee198430253418d62162a99fc1bd045d4cf62cc83c4a67714ac2635113883a444a99cc06f00654cde37b86610c014cd612592fd0f1e02c297ec7c90bc2092c97e8822a6671dd440c83baa663092c88a92eca65f00141d2532d8fda2192994d329045d4cae41d84c6a6531f4441652f9838a4be2993c257045d4c9624a882ca647106c03a824901794c8601f931f88960e9298ec1c300654c6e24d8130a633115434653178c0216261f484c88aeb15d42c4868ca62b21dc317530fa1d6126c987812ea62712544115311a1d6126c099930f801e1fb2986c05901014c2e0668138a61300dc04f530780a6116492b5305807e0e92981c46514694c062f087eca5ff166432852fd802208ba97dc059015d4be62b785930aa94bde02c9116a5eb016405852f3849a2d92978c41b00ea02f2977c24b01654bb62f0928d849608c2910c523243f1ba41b782f6a3ab095487b51a78302469c8e6c007015d47262ed82550c6144ee2cc83c8a19b01d44054a3580c60eea517c0590f0243b405848ab8162002411748a5a1da226e12590f69133217c42b8704912b0164449c24b0161223e140928c910f040c09148858c7e44ea3b5c3930ed5220e02291cc91031074910487f8d7a472243dc6c3146921d62448a2e90a71af486645918d7a16422c7c6bd0b1d0e961c983a487530e4c1d443a387260e8a1d3c393074d1b2e35c86ca8e531aec394472b8d761caa393c6bb0e4d0ee61ca83b8877f0e541df43bd872a0ef2147c27b051d0a2613d8288851b09ec14643bb872a0eea414c281243d202e20c91d48ff3202c3fc47c590161f12401c88f10511fa644787e89003200c40047d190061f423dfc8030f7d1e8e40187a28f2f200c3cb4823912a208a009c89500251ee644a87b88f4f214c3d3485990f62162438c89b10fd215e44d8898909f226c42b47f591361fd23d4c8a50f51211e42788aa8fff213c3ff483790ea20da41ac88710692076443881c886b224c21a47ed91261fb23b3c8930ecd20be44988709057224c423466d910a19b2414c8810cd9209e441866c886b20bc21a43eb90520faa412c82707d5208e41283ea8fdf20ac1f547ed90460faa151c7ef05451fae3f682a28fd31fac15147698fd20a8a009c76900251d9e3b38012a5d7026c04c8194a1ef101c87b52e980920ec28dac6c12369275621f89d484c71b0c131472181361c8209dc09b027504de04d8136827b026c09e413f813604fa1e5c39b07950f161cd83c4a1b3026486c40bd813202f2398c6c30e610bf614082fc85f70a0417d47398d861ce2399c6c30e6504e604d813888830e7422040a9812e02a239bc6c30e6d434e36290d28b471b142d143c787360f1a2aac39f0aa90eb61cc83ac87670e641d943b187320ec20e4c2830391433e36390ce88db1b1c23644758d8e11d2237c6c708dd11ce3638472876b0e641da513d873244f2973c44309c9213643a884ca5cb203c3bb43b580aa115c2c483b4a5c710641ff52bf89564afa970c46507d60eec412889510354b7e1f784e490ef213c43b52dd8ada15f434652db8e4a18c23b5c03f0abe1daa96cc06b00da0b0296bc5db0c614b568a185fea5a711ec04051cb8732472a3bfc8030efd4b463558718a59f1bfc26452cd80be479a965c11b0a7206e2964c05f2509440e151866d22061fa2963c225058107d612281ed83ea006c0f6471f8d561c7a962c2e101d94b0e21c84b8a583061416052bf89521a3295ec00d02654aee01f876aa57308a416052b78eda1e823f8c2a310161fc292cc1310f3b22543ce47b1a4b21ec295ac02d01e54ace16f8386a56329d4351848314f94abe2649165837220f68b2883ca55b175c2ea85490b454aae023822703e94aa61768b7aa54f09140fa43af87320eba952c42d12d94a8e9508ecb1d72051c77752a1a542050c0a88fb2a5433fec0a58f90a53f1ddc3c1c8950f054a761ce83fea5370e6402a83b0a0bb417437b9064a3e3026c8f850db8502436a420c84110ea204a94cc4a709c94a5e3738734a52b1bfc3004b5192fa194a5a5cb5116961d145aa5293a25e09d2948c71d048a2eea947c24517094a3690f84e6a4f30d9c93c819aa517029c5c242f985020db417c52898146017c01b92878f0622543bb928582360202941c42f18c54a06940814f028a054c75f5281a50205540a68eb4a5033b440a48f96a4ff240c4948267124111c6363867508e149f629d84c8a4f70a0417c527985560e1a93bc6f90dfe3e0293ac42d153549ce3469235073e0ffa938c6f90dfe4082937d203036149b61bd8274a4d70df418b47db90061f6a934c4370d19499e08d807e90ff21fc33651efa3de2a9292fd25f02654996025815b24c7033407a5261804607ba92fc00d0465) (ReplayFast.packedGroup 6 0x1b841ff472785d2048a1afc35f0e4d54a600a802303e5549e1268230aa4b0f5c037913aa5770e4c95d55238db646b2a90c69909861c12a8fc6d30e4d547634c82cf061e0a2aa8dd0070dee402aa8cc3730c82098aa8bc74106aa0e12a8ac6710cea142c23782b70e69544e31d8736aa230d4c1c2550f93be1ccaa86c13505f1542e2f5861aaa131b7439a55078cd210c290ac495242954160c084a1297202baa81c4a7083a0ffa3fac03d01411f063fa87c0aa030dd439c54ff88824f32a7ec4e509d6124c37887ed10ca18028adc3f122b614741ba8732a9f717ac30b5223a376488aa7cc7c30fc151bea37930aa9ef129ca6e54f587f21862a79c3f909c953c6025816901514c6622e9318a9df12cca76c15b261553ae01b94e982a2027a9a4d3490ee9539e36085cea797187c30c86df279551a699d849528d1539634385f4a9c717bc2f6845708a21a32a70c175015d1efe3df886ea9bf06f40e854dd883e147aa6dd0e7014153660cf8274a9af43b43e954d5849643b4896947b29a70024a41548987365222a68c59d0581533e20b83c8a99b2034a65d0ed293553260108094a98f12cc0cd54c580b2530e976824b0eda1e5405654c180764c7aa5fc407266152f63c7880f074952ee2f58652a9731e5c41651f1831647c2a5bc3ef01764c2aa46c6b3291952d606582c0a62b4c543f754b38012020aa49c03b292550ae124942aa9630bdc37583fea8f3112ca3c54998fda5262a57c039266552b623284fea8fb178441687a30fa251f288fd11f03a152ae01d844b28a621041d254a98efe020aa49d4932219529e3ce87c928fb51f409754a5896212bc2b854a38bc24cb42ff54a18fe22242a4fc0410abe0ea2a4ec49b28a5526e0318407015d209640e8824a93320eca29522380760e949118080a92f449ca2952238886488aa4ad453107620fc8758811025e000c1d254938eee157c40783a6a92314cc0bd840b00c6119427f8851291f1e5c9fe548d83ce4552a04c11b28114f662f0882287bb0f749ec548b89fe11841e35489883248daa43c2550165521612594838bc208baa40c13d27e204e2a3fc22703e151e6a3c83a4a8fb0034117547b881a445aa3cc84126cd51de37b853b099951d616586caa8e70aec12f547189ce139435686df0d190dbe374836f0e655056a0a8790a8df0db409e546d90ae1c0aa35c837103d160e3d881b28ae315c42c1868ca8d3449c1f554678f1e266487f5465a6ce4ff4a31c7971089518699390e921ed517e0ba840d016618bca2ec8770f29516e23b83baa8b3101ca2bc17525f5502602c9408a8ab16040f85453889649522a8c2090aa20722a28c55f21fd513e0228459260e03bc07a86b302424552a26c10f08e543fe2ed90fea27f0e9489f848ca573088495c532b8936508c29790eb2655512e250944988121fb2a23c143094205dc27f884910961e7440e812f000e0eeaa22c4410d19510e0a893d6a883114c9e6543f8012442aa1ec47b036550ee0c78191058110fe21f91fca6cf14bc9b3543984ce2c3aa1bc15f286b033409e5433a85a4b22999d2c900be100c2329332a8630ffc09e86eb05ed50be25384e2a85b1ddc3c19308a85705c405e542983ba00caa13c2130bad1fe63fc866ca84b0a9c0cb542382ee128409754218bca08baa0fc07100e60b02a0ec055096e12d42ba9256a583062496053f5819a4fd4985541ba79a0ffa9fac13d03124fd2a0cd21f0a4d505e24d8175025e1e6c0d9528780b24a1aa0ad1bb25094d1e24d8175268e04ba9ebc39527ad4c4e989878ea827008c0f85411a46a444aa07c6530b4a195aa06d29f2591502e87480b2a7bb0e6c9ee540982f614cc9fe9407836650169018792a8071dd487693fca803047c16053ff80f20b029fec40b02f602ba9fdc36d05ed43be031840702ea050c05790ef013d4fe6387845b09d14fde2f591138136444a9fac82909d14fce274813d27e30db441453ef85b6048a9f6c11b26194fae9e7809ea277106489d53e98a5a13129f3c57922794f9602580a8a7c7092c0de90f2a7c316642e853df8476013405453dd8bd64b8a9edc5d50c1e174a9d0c6a927414f662bc92e8a7af112c8ca53d58816060405941d78136033407681d700654f4e07686b501dd4f4605093cfa3260e9a9e6c5ef279717b434653c9807e4efa9e3d39121ed4f1607680ef27871ad48aa53c1877a09242c68650a77f4dfc05053bd903a20fa9ddc46507754c9e2f281bd264d4ee63c5882ca76f1e148dd92cca76b4afc34685ef07fd4ece15b8262a763026421093958cc617ac2bd9394a73300dc9cc53af8aae0e9a9d6c82310914eae1cc83fea753084c04153a780a60ec297fc5eb0832198c97f53a58f1a01fa9c0c40b27014e8e0e285950aa94e8616e86cea73f033c220539d8b0e4a6a9cdc21727074e0c96648a5914a1dd29ccc44b074a205c3c591eca72f00dc10b91ed0f121e143de91bb1022479c04383a50012045422180f7839e0a1c078c0f7003203c29cad2f927114e4e10b91ed253e479a9c8c78f0f0602821d5c5710b060eac95f84e9271f18241ff538d896a1a329c5c85f109e158a9c4c617253b1c3c38492bf253a1a329c3c36b10514e168869383a53e47b29c0c181015d4dfe452878091571e243c0876d21da22aa9bec03d037a029487c910aa6f7))) (q (ReplayFast.packedGroup 6 0x544ad6c4c92b574d8c42255a781a211028ced19d013d566e0a89553aaa6028a9ffc07727fd563e1be959a984b062c09f4af38292469a0bfc04f24ad0326064870f02fe2bcc61281690a7a3b52612c6ab0e1e03245798c250a7a4c1c8054c2582fe1c4c38780c915e61bc4612534b80be020295ac05d0fcd30960a0952f0f121ffc612853d02be3e6c1be920a984b14f47ff4af5880a0eea579c17f2b1e032438786ad0d561c4c3518af515e60e2cacd92b495eb1a8c38986ab0d5a1c3c064958f02fe2bd41be8c2507164ad662984871889313e02892b503e5309e5d88487174130961c5837d14352bd608a8af306fa2bd2611c03b27d92bd61c58b8b014e0912579c1411ffe4c1c0b490611de654bc3c392032b3606e20bfd58f01921abc38786ad0e2603c427284a7095a05fc7ff90791f6e14d40bb95a702863bcc1c5959b15de03040ca417f8d5e56ac0bf8af306fa0e2c6054af38ce20c34183838b184249ec61d82b7054e2b9e048812282ff1abc351817f15ce0e2c1be8c0e95cf0c34183838b18524d2c4be8af318d2068427a902282ff1abc35586750ebe1d143ad8ae704f60c1c165838b02fe30b49a58af5219e068462784f3204505fe35c950912fa45dc1a6837306ea309c6118bcd15d2188431d81a1184a408c7cd81fd10a605fc4304ae787163044a84897d06ea301c573812503423e6aad5d5a72b5314f42989022ab4f1ab4351867515722abc86784791565569629e81b8ab470da490b55a1a9f20a32acfc2f7027956760c482f6ab1f1abc35684df2b1e03c2acdc3831ffd4b8e1cd92e2ab1f10acac755998a86440aacbc1432a5d565603a841b078d4cf620c933cab1f563c35186ab2811564e08391fcab230adc1538122ab1f1a8c35586ad0d5e137cac182e50a4a0aec08080f500a208aaac6c425078d560e048808f281144de0628ef283eb0e2c54d40c98e1e07d474d80c92b1a44dc35586a32b054896912813cab070244a04c42f0bad07d6064958d022a44dc389870f0d5e1ab4355807d03ea420429f902b218a560ca04898781823e2a064c7130d561ab438786af226e56344c380c8a3870054a0940c99d3603248e141f5a0563a6c78f80372102053c0fa80a4a3873c7c01b8115014207d63c291bb010e085c0fa90589fc7016401b91c2819340ac08a90812b06012c0b4926509ca03d47f184a701924314a11817721d61eac1bd81b0930f563489b87130e1e420435786ad0d561a8c8158091130e3c7c0b4958307160dec54d49878122175c8159307213e0454840814f007e02943c487810f0a473c40c88112b1e42ccac8898701863e2aac8c14f007e02943c3920306f606e24c3c39b0cb2022c048902b0a66261c8628427094e0f241ff837b04ea18dc12a90c8ab1f00fc8159081074a030c1c58f8b06f6018c203945b1875563635786ad01e21c3c815871321021aac37881412b1a4164983816902be427c78f8fe3008202943c487ff06f6482aac6d1370d5e1ab4355958b80a203cc947c02d03e144de389870f0d5e1ab43559137251d561e230957f880e28d2947d57f1d36561c947902aab13092c137528f812642041c5837b251d561e0b480f0aaff4c1c84f803b2afe1ddc3c19588aaff561cabf558981e205040b4809f1e3d561e08d902aa26f1c4c38786af0d5a1aac0479137260e427a044c0890f0944de84091372b0e3c7c0a7902aab0f560c815558583024beaac1c14524ca3f8a89bc1151d3655fc3bd92030eea43b43bb87830076420404f8f1f2b0640ac060842308563e2c02c837b27fa06c48628171094e44dc28f55839d3600ec08a957f0eee1e0c04f8f1f0ef6480c84080c120560e2c7c5837b03622a6c0ba81631fc5560633390c8aaff084c043557d82d603c2abdc4db0d5a1c5aabcc51306ea1cdaabbc16d015155d615a838ca99f47f4a67846eaae7038c06b8032aae311bc43a556f83860fd41fd804700da00ca9a4c57516db015492b4a6d96da4d24536830114e14d265b68303060e2dba5c1c0592692020a5b6ca6f16da0c345ba4b73aade2e445b98301170555beab78b7506122dbaab7c305061e2db2082c105020200caab6c03b010155ae01f80a0a69f09fc142934eaad300ec01c8da8a34f43ac876840b234d559e2b592bea7d700fc9f55565821600ca63bc059015928965128c77144e11f45154c77890211fc63e4a2598e628942448c76a8eb1a54a3a5197807e465aab1c3f907de558636286c30c99557e02c8082993301dc1e44c9580a203b2649c3f507f60acc03d91d8946709d4a6b90f690eb28cc43a8c9308fe11ec64c4c93992a12146514875890e21d42408c92a96b014407880ef04fe52d2aaec593257d556e96c8094aab31e0405055578cba1802aaac1710a3d525ea4b8786a39b47340975553a252131aaa8c49b0991553e03183bcaa9b0dc412f5351849609d43ea87d30f9243b49a89482aa9709d43ea87d30f0643b405080010159517e12a945eaa93050c0515547807e53a2aa2d1270999550e3928500a3af475c05255419082132a400c801108954fe2018465288d54f6225953b874a2104263553982420a4c07655378f121e540508001015d54d62f08232aa670c9c078553180be0eeaa97c03f013d54b639b8731054e19c4367413b896604ea103c03323b2081c160552b8dbe) (q (ReplayFast.packedGroup 6 0xec4528ef701421e148dd87890eda41f4885800925095a6624a84c8a82b054492548978ee6225c382507da82a41f2b4ac3ff243b0e7490e54159b7e41944528ef7007602843c291bb282941f683e9082a82b0f4ca0a507d9b7e41944528ef7007602843c291bb20fa3d94af19415a59241ba83ecdbf18464192452cdbf20ca00ec0608f6500b22294841941525ed22960608f6500b241f46df90650076104c333843107a641bc4529284a47f104c91f507d9b7e419401d907d20ee5a5498f906f2d2f205c3bf92c8a0fb36fc832803b0a7e41f40608f6528070164a019284ad2b103c08d8dbf20ca14a401d844b263e44fc40b84610efe4a1402b842b078d4fce0b480cd095a4fcca76569382b647c2b48d3c10ee95a3e03f800903a140de12694df04e61eec3eb4dbf9b7e4a6c81b80c120063d9402c82170072499e9f19266a46f0e6422884cf246d420612691349b7f5a148408ef7006e02843c4886d07b24a6c81b8dbf210643fc2ab93a6a5370f642c0929aad1b0e5424a84030fd95a2e0279682ad13017c9dd568787b2541ab42c0532d070f642bc83b0ad03017c3c0967f90324eeaa45c40b291559f62bc83aca23f447c1d3567b842e016401c94a8acf3176c8405677819a04fab3ac03727d959ce2219304a953020c9f1c77521da1ddc3e493e2a1e7092c8795387a952205a88cc40d04aa4464059906f02f6103c83e853f086149561ec91ca9f7710dc2364dc1892a51226dfc3d924aa41dc20983991b8236fc9c3814b1f76014c04d83af07621ac422a923507fe12dc2b6868ca70f59cc92a9077007a02943c4878710da1ef43b69127270e104c33384310a52131c2218053075d59ce2ab967187b24e9a92ac03d24aa39cc10b91ed0f121ef4a6f8557260d4956801803d07b64ba42ab80a10f121e1c43687bd0eda449c9c39255239641da92ac3db00920ebc221815124a94e1e1f485ff037a537c13494828cab0cac9c3464f8caa0fc43274199aca60664a3a566f819a04da98ec39b00f24c729ddc4032775192e323864b07fd59b636b8704acd71a5c36b85fd0e0559a634f828aaccf026c04b92a3a5024a8ab32c1fd0c4e214ab31c6932cc30b4c365565f853207cab2ec88d0d95596e2e381f0acb30cb41c5565786d60972b2ac69b0515594e34a8288aca31abc8aa564f85c64422b26cf3905da3c8ab25c1030325592636b91acac8f0dcc39b56458e821ca63698728ac870dac17e564186d6194a47dc1472bd123be477826d11f54af636983550fba1f7c3b888a3100e228439483850a5e1c12118d12d21d608c411683e9257958fe42b888aa8171034a059326abe31034af8563d86e65422b1dc6db0e5158e62ab93eaac6f0f4c89d49a5934a04ba878c78121da1e243b690f0ac6b0b743549154a783101c9e05633867613a218cc14905da029418c89c18ffa1e1a4d2c3e1015d23a647489c1098626924d6d1bb00fd23a647484bf098226b2474c8d5097a23a2affc39b073a564aaa5d5ff1cf6552c0618f6caa9757fc73d954b018a3bfaaa5c24b2016427c1c186592a9609d40b8817502f61f547e190970f0612cc0518141261558c613c912f014558be3cb8850ac5b126c1768133256e549ab15c333071558a60599627a9ae09d2a56c495295958960a880a2ac4709cc1668274ac4305b4b03561f82aa028ab0ec1bd2215586e389868cac1b129c208960cabff427caff83832015581610b8278abff57fcb02561985e2097a95ac05b256957fe3ea87832bfe47b477f561789ce13941ff87130e1a114c90e5615852208940f5560d8a7e148ab01c1bd046557fe805960d1f8603047b69603207e0134333909d25ee09543ca91cf2bfe584e0ad80a8ac07580c10b900b01823db432c92f704aa1e548e782770706427ab07d2f704aa583aac2c40b2b0948a60ba9228ac23224cb07d4d704e5581e0269606ac1b427c0608f6d201605d41c180c11eda092cb0294d718ed48a602c9228ac17092caf4465787ee195a0c4c189019a50c2b04c37b02a64b2ab03c23701510f9e1be83e6aa4f1794a9356058cb209d412696038cce4272b00c2e5045557fe32c823724da4182afec1c9006557ee2f281bd0c5e57bc11755f1abe202c2988c2ed0bca4c42afcc115037157de1fb8032abeb4f4c22f80eeabe71d3461f5261802a4982af8c79510ee18c2af7c7d110f157b620783d52bd701bc1e451178eea43b488b47a1a262028a1f3c6fb062d0f961f2800f07ce04cc17687a10eda08ca099c2ed029a04caaf4c175036a1eb43d5879d21da02cc05683e1000e04baaf3c153245d579614c81eaabc701d489d55e182ba47c2aefc21d038607aaaeec0cb023e03caaedd129014557662c285730d19575e165828cabab1bfc2ed91d6aba707ecae8472b86c21caaae8c5430b21573e19a871ca44b026c25b82f3244928d62038a34ab9b15ec11d911aa783018c8768819278202c2a47d30300c6523c41055cb80be11949ad83baab93126c0a3812eab8f054c2978495259d55560a780a4a917125441590ed0a5e4ff40bd8057291528d640c90ed00c628d405784612aa957161fc860709d1570e02f83bcab83085c04155bf87065692973c14125cd56f6372950eab7700dcadcc151286521061d28841098956de21b95b5821e11baad9c57b0c3d56c61e683aeab5f) (ReplayFast.packedGroup 6 0x5a226e0c5db1b815cb637f972cadbf05c483755c7886e433c076479b828a5b7c3cd974ca457197491551658a5e571c0a991648ec7198437c8762af6b442c3e3922aaf6705140d857b182ce0a64b90802d19295ebe2ed84050fd952ce01d91250abe085c40b911f0efe52cabd6c49b29555eae1b48736af53020404197a7822a084cac5480190020c6abd2c72519155516aa28812af471bac17d57a18b420f2abcfc1452dbf0bb4b6f51d1894e4742bcec80f29815e6e0b484e4af33205c3bf924e946f275407a80ef05b628da8e8d1d12efd5e5e10b924eaf2b07142aa5793a2865e462f08600af1f0934b8a578d842607c2bc5c4432b155e26176814515215e1e0a281b8a41b0df4906578587061c943b157838b320f2abc0c5db0c014c5e37f8153262d5df6bbe81f0aeff05a4274577d805a03d2bbdc37b245550d607a802d03e54e2e0ad94348b1f150c9c5858eaef321c442f887eaeef0a64ac54bd997b22f5c23b8bdaaeeb12547395771aee24492bb9d73310295dc6b9a8814aedf0dec0a2973b2edb12140d8574f82425d3a997d329101a4cba9d6c4a1275a13fabb5d12729395cde892973710295da619c81f0aecf000c87595c8aecb117c0795473856e51cabb1d12d29055d861878198aebf06eca41575d84fe0a0c0f8575b80065722111c045023e032c077421d84460874160575985d608d2babc45b0d195d560ae813caea7119427f575182060b02ba7c2951929044e08f80cb02255d360bb973aae9705ac27247059006180444e8704ae93449440a876d2e8f178499f5745a58241baa4ac44b0936051ca4a574390da43f2a68c3d7110653441e4574186d6097ab84c5e52e114c8e13a817126455cfe01681eaae7b0a64abe573b828a48bab9cc25b25e15bbe20d96eeae6f0104b9ac55f2e6721b42f0972f21f95cc601d82170abe537ab97c76d0f7a537c134933e898f126c26357198cc20e0cb8c9342ae5b06e441e84ccae570934318520d8cc21be49068600ae531ef4b93d1bb2d1d58ce932815b095a53c4b1993f2898f051c26352138bc2484ab92c3830a6a06d2b91c2210b361752b90c23722314b1e10f92c6a427484cb86571f895a13a28a7c59b229d5c3e126970ea427484c99f571d828a0bb4a9392b72dbd5c6e436860289ff05dc25084feae335c5c13c51ddab8e1bfc8ee571793321f52b8ac37b028a0bb413a82310fa55c4e3928c64ae2303340ae8c94ae1f50849099450acef12ccb3b570d8abe17fab85d47107fd5c26126862eae0f0d9c1c3570582b659bab81c38304f15c060a9852f2b8e20f491756ff905e2192a1bc14f036906262568188a85312b4a1b53a98a760dfc0da41e983d250a2950c27f050607ca930c05727524982068d6dd027a03449e65281813a4a0495056fdacee05bab7dc03f02965be6ad596f78936052c26456f583164364b79c021027d5bc61fc861aaddf1b1436380750795571630f95c50c395bb60a0814f254247c483856eba002055480f56e9886e117ab73c0a523260e92b72c6c5079550860de9420a6cf05449b356e38c2e0fe42715531880a54c2b70c4a10fd9512624a85e528915b7e250817702615b76142828102795b6e7f6814b1f1d5b662ab93889383112c8cb4315814a270418a56d78aae4aeab6ac0cd02ba014414c80f4a71b12dc9c651a3a3460ea2b69c18b20dd5ae601f96b883130264837815f03115b4688485cead9f007401881ea85230a440f656cd87e21872b65c3ef027145563599154ad931b1c08782c0ad8f0d0c09a834aa9cf1b14a7352db88124b6ab29c15127d547ce08591f2a23f010488f52bd8e7e4af2988c14d262154162059504a68f051c9a341d780a2075aa0bc147282d511e2019446a817095ca0555cb8806572aa47c407291d52fe03194bea657051c995555580764a128e4c65d2391066616581988267126c09948e9828223a21f2c01107c94c0e2039302aa7300dcaaa4c93808a54e221ac2b119250e5e1cb8434aadb154cab655dd808a5772b22c2cb2ca5577e02395deac770d54b22554f880e553a1adc35b2c75575e34a95d68e4f041c393552386b6548a96ad2d5074d5b1620f819106e602f2b61c04f075d5b060839198a5f317c497c49d58d8e2752b5fc3f10c355af62c695ecad770a640f647c38f86227ab5cc0a12d6f43e411956b58206066ab56c38304e95aa61b28264acf31c547b255f58cba18baaf2c49509fd55b637585f4a92f0544973d4972a8d14064158500a3e7041c23495f4a2e745cc326511980a25792841d30525ce54ba83bc04f015141be0af91f2a0cb0f6c974500380be55b27b2c4ad02ca13a277bc53f111d39ce2998465080613fa452c8a51ce63bdc0618f649def229473983df2d5a3bdcb5490772396419401f80a10f121e0443b90ed2d6a41bc037840f2a4a0f24841858d081a095480186590cd259e43175003914a39cc1ef911920055ad6b5693c91ded5aa680196ad1dee229473996250f121e043b690ed2d6a41bca9296a8ad6b5ab477b815126f55ace33986a52d63168c2e856af85d21b3ab56c8a5018a39cab55c40f078d5aa6841943f28f55a9e3dd87caad4b4b4c1dd48a5914a400ab51c40926295a86225933aad3f0354019569d89a20ffa9aad3550f095a6e2219196a0fb01649fe4dbfa742175a452cdbf20ca)))) (q (q (ReplayFast.packedGroup 6 0x4d3a021c09700854ce614082852fbd010e02193389a7b05c414082851a2a346c0bd813f096634f2a63c2af05660a041428137298e5b72a65d4cb0f01643e141827f0b0e07ca6e4c281050a05c40ba817b1afe643c6e44d8385020a146c1990f1bcd5156141827f28a9644e0298032a6730a0c142839b2671644625095caa69f05a49a758c180d26302c87c4b3027d643655283091521642e0b28c34b21305ac1a25907824603b2c82c23d015130d625696dc98370a0413f9905320e30d41808c1ab20f0a0413f8305061e3022c82c28104fe302c610830918a9640e07782db01e960369e5870f0c3d57f603a841b07360264c0683c913aa1674afe59018aee4ed2c16d82d1cd563e60a198f8b1ff050c7d258fd829e050c7d758fb82e2160e2c18086b1f343aca25800f28454c46875989326215d5606682f32ea963360a998cca33b050c250919d0812027c00793b8a9cb1a0ca7258f783665794c7ac82b0f5563ce3c391270a721332ba2d7451c0963c60b584e8b1df0bacb7e55678aee559ac76c0cd02dd63ae0a18fbeb1d30fbc27458e7806e6396a0680a0ad2f155cb4b83a6b1c700c4ab683feb1c31e14c6fd1bb2aa963760c580bcb1b71db4a4154dd8966062ca6e58d9a81a54e2c6bc1772b956356175813eade75bcc05e58d38966062c09c58d1831659dac67c0cd2ea949f624d814724f920964129688b19b1bfc26658cb8a9617d2c64c6e50be9631e24a95cab18b19d486758c3a79a61c2c60c39900924762c5fc03d014962f643285feb177248c0e68932b1731a0c38c58b7820e11ca95bc4952a79082e232817709fe12840a2884910961e7440e820b025d04b695b812cb16b11949d6587d82a261f2c59c1431fad62c608193c4b15f137407958ad8e121c3c30696949bfb37ec6fe82c0a2f319d48bc4da188ca0ee26cfcd9f1b420b02b76c1512dd962ae6378a29090e321ac54c7153009629e286846ea1f343e4a10561b8e1a586ac52c6730be929de53c8a4d09e629dac46d88d1e7e053c7ae58a388a6033c0775435853250d28c2d18502a2050c71d543580a250d2098c12d026200341f48232b1430dfcc4fc53d03695fcebf98fb7029e3e6a9aad35501496276a63813cb1370ce40795083b05614fc3c0880d2105626620391c4a97b110ca5e5897b12e053c0aa901cb12f3ffc0a89072a86b0e9c1d28557088650d2c4ac49b09955aae03783d52d55082e00393ba840f081c10582c0ac7358e4273589385da623ac15c4110a7e60aac48c6a30e35623e1f083e324bd62360a881551e71622e1759676b1131bec90a4ca588ca14c43928ca4b10f0fe427458218bca6082c42cc7b0eae30eac41c03f31034a1c04f587f8df61332b1cc1412c714a6629f9298b0fb050c7ea587b880e102c8345879a03a052c7cd5877a5ca5302ae4c1752b9161d619380f4b0e7205c3bf9284b0e31c5430e586f8cfa117a8c2d1851c99550e20684a10302550a599cb47169a1d2c59955c58e2a5712c36c17b293561ae9d086cf0d4a07c2c34c3690ca5619e23b957eafb35f641d353f588864fd2c32c15d2615618e36286c10ba961860b8815d30bf124c9855821807e6082c2ec4932dcd07ae13f828303d5616e0b8949ab0b3110ca175857829e05447355855a2121b3c35384e8b0a7119481353f1a0de50a49f8971eafb709fcbed585182364712c27c8190f0161368b3809eb0970594390514f80e6453aa9ac2ed2a6a003409658498e760662a24d6a729bd4dd6a24815526e95f46a2497d0b08f1bc4b7358458df2609abdbd7b72981610e40c90a72d1242e2c20c2b50b45608ec118604b07f608c2ff583d88161fb2c1dc6f7304d60e63418716b06f1c94af851c580b24712c1ac6c30c9d60ce14982c0b06300b400d80f4b05f112c85453e187a64f82c16c4951cd960ae2538a34b05300fc8f058278cb65e02c12c55727a1608e01f94dab0431034c0fc257115722ac050581da71a04faa69c0a10f121e043b690ed29a5606e3c8881d2605534ea6980b0abab0554aea5819b02a1aac2eb58178afe1abc0f658158bae17542a4858aaf6f5edc406581385da05241189374b0231e0c4079082b01f15fc2b7868cb01b01d41e3580b82a249f2c04c14302ee5c9293ec6f724f95b9e01f84e309ce110c0a096e6b00f28a42178a26b00b12b40b284e6ae230a64b8853f582be12b49fa56a580be5a92b8fc15f2e3d50be29f942eaf17155cbc540f7801203dac01c2992f51600610b80890fe95ffea98805f25a55ff620484feaea714ccba9543d88ee50f2bfdc14303655fe60a896998a5e5a62bfbc2ed04615fd617582492deb12ccb7a57f38292050c7ff57f186c60c8c41457ef8dee475ab70c4032dc15fb6a6d90feafd74b04978519d82864674bee57e990de5f9e3c587f4afcb0e0c0dc57e3873e071401957e18a6a0e0c0db56ad8cc25ab22f1c5e3093e1fb2befc4ad027d5f760a19422912f128c44b57db85ae0b02becc5570bad5a8e25096a2afaf5a9cba357d388965f4abeac44b0936053437f97d3aa825302be8c80d29815f3e067845eaf9b21b487f57cb85da549abe4c00d26515f1e32086490b9d4c562ed9314af8b0a5407857c3849a17940de9328af83208c43953d9a7b22122bdfc6ff029a1322bdec36507115eee1b2825eaf730baca1457b79032) (q (ReplayFast.packedGroup 6 0x39baadcc1750a72112c24d94532a765d9c41d53f3a7e641cc7ff98732b814fce0628e6f1ffe00ec08d95b908864fcc0b480c11f6e3d840ba91c508164a6473655b9ab7257060608f60ab7300ec7ff9369a6d24fb2adbc0cd28de0872943d28729d5534622a92dca8fb43b4ca4544f809205041cc92672fe6625ca278721260e1164a14809b2e9e03d41b692d903d14cb640c9866a4cf0334bf940b58496102c0c092fd28fa1e3c00580b4a1e701bca68507b8bb61024afa5079872a5eba838ca79085629ca834c001000a43ca82fc17514b140ce01c95c09ffb08eca784fb58ad664027afc5db265a43fa778c23b0c3139b683c8ef1018a39b47fe907b24ce40cc94d905f1f6a41c4060998b1ebd3ff683c8ef12b6e41e47788ffd01823d7a7fed26720664a6c82f8ffd20d23ed483895b911353ff693390332536417c7da907107a6578c7af98731ff966568b9825cb31f19348b99296a4cf41e477880c51cda00e410b80c11ebe01649338ffcb3174bdcadcd79d0f1d56de0628e6ca0f341e4834998f1cda00dc7da90712b723ff283cd98f1cda41e410b90332536662c82f5079b316417c1e9840f20f241ec89d8599002a327c1d75079b316417cc939079253640cc3fa878121da1e248e7886d07a6663c736865d21fe4bdc13985571ebe09241d695952b6e4bc2c93c053324d4e1e9c394c0b3270e0c4525991a2724d5aaabc5db2aad663ecc5905f07b64ba42ab929b07ba40cc83c998d8fea00f4b998788b317465c7da844b20e163ce9288c3ab0f7112c0a898f32a8d56c61ec923e9f6b3ed47fe55a588b250ce02995b0a7eb0f4c91f4fb5a7ea3ed4a1980c5018239b47af805902ea495482f95a531be4beaad2d43302d203140608f5f00961004206987b20f60f4c99e8599193e28daa19d43324aa417aa19cef128663d7c9fa8fb502ea050c01f952f21de1e0483490ed2b4a39b4a92907b290f1034a4355a5a7ea3ed477894331ebe050cc415433a7ea3ed40a195a520be030c22c80531cda56c401b943320d156969fa8fb5028654bc3c39203018639b408d95bf114952f61c1811b2b4949be9378792a7eb52f47af925520be0304778803f331641a47fe80c31cda017c9428777101e4fd498254bdb31641a492a905f095a02accc68e6d018a3bc401f906f019a057ca3781710336526ca5e8222b31b662cc3d925520be3ff401d811b2dbe4712cc5d429095a026c1cd840f07fe1bac17b836d20dd327e1e28c9d99324daa64dd13d018d312e1cd840f07a654aca838718989314349b54b9b973631246258757193d312639e874b18912e6e64d8c470e8232725cbcb95173611e45cb5989a74203b2bb4d76903dd661e320998586e61ccacc1c6ab22c6162acc0c68b23f965fecbc914532fb65e4cbe597bb2fe4514cbc997ab2ff1d0c3a5873d18cd65f63ab8cc4b2f31d743a39978b2f71d0c39d8c62b2f31d4c66159778e761d1462a597585661a2c23759738e861d2c5c753659df2018c75343a9807e4d941d454d78496535c449597188b258cac6fd8df0f214bbe3c792eeb2df01f4063596d806e02843c392030f0a46ec3c4876d023614ccaaa924f036e0024133822cb2d712b40af84e4a8cb4d9c0a89465108a0004cb4c78b29d15d5625b9754a6b34eec9ac8e72b2cf61d47b2596588865c7a0bfc55702fd658e1bf81b8a0ef05fc83b861509d1534e12594d280230044885596187aa10c209dd6fd0275657e8748234aaef08f4abb53e5847a4f92caec4a70a7e652e04b94f102d2652acadd0ed28f56566126962507064a4acabc53f2e9565561848198b2a7176c32e9294b2a3062c2915873a98200ec02c9872b01758943c4878710da449c99b83e93015653e1259337329b5c5cb5652cb82e20e0c9a84827a4064b2a36ac53f094e1c542fdc16b09cd15162a285fb0daa209aca5d8ad09cd05860b09606b29305d4a4d594781461e243c3886d224e16262c48602b0eb05ac066987528514d6e205846526b655faca2c2090065650e17186a50d9d5d863a99760b283068ca8854f9851253e410d577985920a32b5fc6bd0a865de2acfd6bf0ca50876066974f013661bcc9f9139008e4b64acf80e5023e0b0410e81c303e200cc358921cab3f033489c93d32e22117c21c959eb0df19bcc37593f8d1619dc22f593d8b0e4192c9dd93b327a314c3a58cb4b27b1d243b08c68b2771d743ad874318ad597e028965e8aab17b42aa5413808e504c04a450f8a1e14141ff59398296027ac9bc14901495f9629d97e4a4bf1a9c36747a38f461f4492f48238f3a1f24c478822b26b01d420d83c8a953085ca544779813210843bc90d8b26719dc345827f050a117c07a5931800a442aa54c059295164be141827f00a207c2c96c2af04b964ae10b9134b25317aca8159278af20f3c1d859258f8e09cac91c2172599630604c98c09a7b34540ba8d3ca57b1a6c95e8288b23b0934c8e5921849a37b2c8fc14326f536de0b58a5a888b11144014d7d850205440a18db7285235f2a6bd4d704dd64761258d708127024c4b6590f80aa08e4c8752ab847215ec955591b82ce02a2909c24b2425641e15282b304fe0a14c83591986f624a2c8bc0a7149d5d1e8749746b22b64540d2819d153d645650d81a113e15f7e68382171b655b76a6b926ca2034404a6f534f88b2) (ReplayFast.packedGroup 6 0x2acc27d8abc94bb13d42798ab494af296452b84f114b95a7e1e091fcaa9b189c2c744bd94f229fc25e8a7491470384b4f4203840665e236dc2012a990d7e36d88a3049a0d7ab50d6a1335b4ef49dd5287806e4a1acd5c17b0a5e12549ad59a987f2149ccd3c647330966962f983feb2d365a442259a38dee4852bbfc45d26914b462538399012e05a4983845920ee5dfca9592d0a7fb00ec9995391807e4e449fe579b88b25e6a841c4a7210566868b99508b33f12b4abb599d80764f3c8f6599ba9d60544921599997aa2f9c3a68beeb32f05eca43597b83be499acbcc1ff006515362a680328d271a4c36559778dca1cc2ae2c16b2b8965b629b953ab28319942185121813210848905901892641e2c29d853203162d61719854a8db1a54a3a946d111501fe01c807eb10b12840bb9358a6bb4c0c9ae91248417100c1055867ad124042c2dc403316960ae81782ed1f41605e2a681c8af5f1434a264589a3fe26642c4577985da3e4abb3c63705da3e6ab4ac6710d02162ab49c6870ce6117ab0bc1030a26065a626cc51188e11dc62655778736103c1ff54d793aa00cc1e1811108e54f9603e8122a637059c9f25295856a0a9c1154b83ad2a4a54813804b17064c6c81094f12aee030411d88a51e8e3fd42058059049606f410b80391126535c3c787b90f92073c180822ca6375a4c94a902717064c6c7fa8039042e102c02c824b112606f4a6b96110f1e19643dc87c929be073c99f822d0aae17641808619047a229298dd3df018205040b3815b1e8e22947cf958503021e3c3ce91c926352e0eb49902b252a409c5c19021092a102c02c9334970703047a3840b00b2585c7fa82172ece00e480799711f3e06045c1576781823d1c02c961729663fd2b0bd621114a4cc4175942923914a566d28da7012e1044b0b900f018a395401d9295204205a4253853f09ca139cca580c10886116c8158f4729660e947fa880d2c4260ac6259018a52b585c80780c51caa4a54c3b80c11e8e5d9ccc5902caecf03047a3803b2abe085cae68ff4a52b585c80780c51caa00ec81580c11e8e016422594c1296620544068813102e3fd443690ed1032449c3bf92f7010602048168213022a5ec445286ff252a1314294847f27ea55fc80c529587c20fa4058826925295b8624d86ff2fa5585eb0b9695818a3952b0bc3d92c2d5a4e0608f468f7f537c3df90fcac2f025c025913d2d86115422e8557073210446d28da725365a0c96e8ff5205612c410b803907fe537c91a87bb205a505e43490fe8f471e8c42247b1828e505c0ba800303661ec49f654b1896653b49c5818d02c252c2ae0d39d0476161c9b9842d08aa11749e5536980764da2ac7c7090c0e1c3cb4a54a5896659dcc329220a837014c1cc841107b641941d786b1294a1154a0d5471879a4e72a37c4a7260e11641cc841132ae50bc9d586ab2a56182438c5223901e488a926c147249915c602985710761469e0a191a70f02565aa2fd07d0f222074b44545982f6572a1d5c3ef0755515601b9332a89f14fca18c41108614fcec088776a65b4cb43c053e184b6436221dc43b087204f2942c1cd2ec1499e16c9650a3930bb47cf51c784fe0b64160519586ce066a8bfc74b196d45ae20a843097571a548bf9474974f24d44808269123d2b6e56d8ba715aa13ec5da4adb97562b4c2788ada975713cc27a8baaa28b44dc8a2997918c9453e15482bb02450f4602483d100de025289bc72332f543963a39976a0ff0b3cca05073843e453a835c66727c141861ca96e0a06b10348e44fff819a51ba6bec14f1af93ede02a94549ec31a84bbc411380d6044a624c6a72dd110fe0878c488217042c21f4ef782d6585a779c4a71ded39be04d943087570e641d54dbb87f251c26dcc6e507fd1c86c428c7e8c6f18dc83090351ffe18dc8308ef3239641cc29c8db9009e0ebc7db906b081e1c8473784431b76085c043877b106e123423083c72b2a015c9f18f609f6f1c84737863720c23edc01c9035a53640d27dbc7211cde017c7ff8db9250a4ccc3ba8e6d21da41fc7db94592b8141fe6dc9693096653b4c2d8f609de718dc1ec90609b7318dc830929b1b7136ee3908e6f02363ffa6dccdb90aae3bcc3908e6f206a085c8e349ad842e00dc3fa90e50f0a00244d64db98c6e59c483047218e4244da495c5392aa5223e12e8acc8e4318dc830929b206a00f46dd8db901863d8402483db075e110c7ff944f014a1e243b691cb20e614e4aa983e904964cfa31bcfff07264fcc779803f0e423edcbf9952f232a1e043c28443089646ec839888f20d60e6c20792671ec2469c9f68e6d1cde14fc253942f07aa57b4218863707fe45ac49546378cb216342ec863728be41fa933c88f20d63ffc9f98ef307261c84bf99195089641cca97878724061e148dd84431f6e02640618e6f0236493c9269801042639b481a853f285e312c1229816911f4fcc7798fff0e425fcca97878523763edc01f90ef25923d840618e6e8e434fcc77997670282625c93384ad285251bc44793f31de65d9cc4b8141095a50a4933946f1dee39b4175872102e23ffc452838b2b1e494432f907f2f5e65b473757af9cda54941ef906b289a119461c57679ffe4fcc77983932a5e46543c384430896480c839996b20de14fc0b88e6d2e4a22929f9d3f3018a))) (q (ReplayFast.packedGroup 6 0x5d84452830517812c6658c8b1f2ec22c823e2c7c504ce2c8c6de82551ab51f1615786850e660a0413f87c518d230446358c2d18be2cec169869116530c24592c1fb29f11f1659287c518ba319c217862b21ca38023e2c1f9050209fc3e28c0f18520b1c34d830929f11f1634899c30e761f144489660964b0a0413f8b2516522cdc59c83093091235649f93ef008e07ac3088557039608dc94d86670cb22f146b88d6d11aa34542f2983e978b199c32c8bad1a8a35042f294d531792eb63338659175a37ecc10954a964f2f145ea8bef17da2f9c16292bc927f199c2d882130cb21a1433b82b1055e0a9415985bd0b8e19a43998b27044e24fc6fe8e011a0e306c1c487191b7a0df437c842f18d643946334c1ba262306c6a25131809a08dc9504b6386fa1be45f0493f8cb2199c2d885bd0b8e17243348b2704fe24fc20783c92a52015c11382af0d0a1ccc10982a512a6333c217913107122d8a898c2371a2a306ec8e913123d92d8e6ba8d6d0d0a19dc38c8d5b06fa1be460d8c6b0e8a319a4a9c255081a584249fc659042619a433385b10b7a171c59382272b3e10bc2ed82b1055e0994159807b0d0a1cccc8e81cb04260abc152827f04e61f543c189990c02254c04b804d23b20e344a7893f2ec2250a4a9cb6303c22d9cafb895312aa4762afbc73b0e7e2fda5b3cd4b23da34325b1c28304fe07cc5b38b6b006a1cec0508d4a964f0abc342873304260ac413282a504564194af680c5071a090c6ef991d2b3e2c9c5ad8b6716d61d1c6da4b27b23a2c9c2af8b629bbf0ac415782a5056637f46d98d7107e6377a593cd5d164e370aacfcd6d164e3772ac1c6130e76260aa7fc55f0f7d50266ab94511ab92d5e1218b56a7df011cbae484f8a86217c4278566a3630df413a51a380c6656a834c17515bd417e2ab88e88f8f1f1c1384b2780c6101c12a961085970b2c5d54b23850209fc593828104fe0c141878b229fab43f48db88929fa70f3489e4fb781421fd401f8da8975b43f4432886f21da44b43c5906901412e9eba1878897435c5c13945fb8a7e129c2fd4ae78f924cfa474c04d2eb923566ae8fb71aad0fce125974711350f0e4058015079e4cf42f983af076210dc96e40d581aa435a1afc1431fb103561c5829901a9038601f91a281ab0b6c1af80d5071a0ad4c0b40d585b6035407083c3071a0d9c43e83f30a4246c4aff808b00650fce13f82db07160c74197835f01aa2b9c0708331065a4e841e180e50b760e3415c905f06ce21f42d284eb0d662354045958307fa1bbc90e803307e6025c47483c91fa662dc5d648d581ca09fc46a808b2b060ff401986ef24392b9e16d835f01aa0384072808f0d660e2c196833104fe0e341b28ba701160ad415c8ba1302e00ca1e1c2db14ea10bc1e14ad78966633a1e1c2db15ce0e2c14c80e101ca0d7c3598fd50a920f0c1d7858a87870d7c16d838b06620cb435980e50532618c1c683651faa15241b482b501aa038413f8ad7302e186ca7f85a307860ff282fd17b2cdd3f569d085d49b7f1cf45634cbb86ca0e325d0d5ff17412edec758efa975b13b456d8ba586d21cd25d0c399073e53fc2c54b118152031a56bc5eb2b3d228e373911c86bf03941af44c1828e417a25fc24b11f512f637b853b17650ece2f0994e86bf0e2cc4e82db14ea0d7c196832f066212f42178dbe86bf0ecc1c580d506be4fbc196832f063a130406199af2cde031425f44c187660e2c14c835f27de0cb416d84c1018229d47708e11042e2c42260c3b3071603541af93ef065a0cbc18e99af2cde66d425fced11d563afc0ba8ad68767627407083b307160a641af93ef11460cb419780a91e223bec2af8ee086bf12fcc4e93ef11460e2c196832f063a0cc416d8a7509820d7a5bed87d30f10d7e2e985d732f221f421784bd071a40741b3835f028659bc7ea44c1b13a03841d9838b053212fc9f7832d065e0c7419882db14e613042eb887d085e0e341b3966f31d62df42af98ff2db52df65be8bb7175a32ec56b81251fb11306a0484bc897f1aa416d86ce897b12f426084bf1765130626184c1174112fe25f8ba487fb0ff4afb558387f60fd401950df8bae437c2e653ef85b6672c9f7838b053a1b3cac159cda52a0e32ce5c38b065e0cc407284ea91470e2cce693ef01160cc419699cb339218742f682990392228ac75d8eb200d673616d9574b3970ff430e4fd3a0363c3c0a18fd2b3930fdc30e59c78822148a177c35905dd6716185966c94ff234446980328caf0fb432b4a75811e048a1afca7f14ea2a045378a6b14fa297c34c873b06be2224b3059c385a607e410d59c18ea21cfc56359bf848202a2cdec4ad09c566ee04785d6a5e7197497959b987f6139255acab50c6d66de0e2868cb36b0b6c0628122b367002499448e586ce065a46ac8d511c92b263a28ac895772ae455d873b15795e8603c84192f412b0eb78874f0e762b0a46ac8d50906236abf9c14f02923e4a55ad7f31569607e0a38f26ac7f10342ed981e8e0358fc38059b18af6175a82ed9b120ba18dacd8c6fb0df24242b78cac1158a1d0c56454ff8c365bc4a7f59af86ce651abedc6c306d25f6a65dc7450ea232eacbcc3650d8a0834bed594794ba064ac4ec09121ad2ad676181451da92ace39d8b4c94bb627409b4a578dfe651a27dca5714ba) (q (ReplayFast.packedGroup 6 0x4bfc1e985990792578c8b9807904b92f2e5e88f9d082601dc7cd85eb0cc62f2c1ee80c501863e4c75a8f2300822f8e9e09558979701dc7cd8bcb1c612f465e882171c622f8c0618f2297c701dc7cd8bd1042e2f8c7184bfdb24a58725e8c0771f362f4471880c31e462f8e1ee8f93018a2f86c108eb497a301dc7cd80390cd22f447ca99271f262f4c0608f2317bb0164aaf878d28f52f4e1e9807d0c423ad406391972b2a112c7cb944f1f323e7c43d87250cbe322a5e8c0771f362f2e5e58eb5270a5a147c9480b8f9258721e1c599193d02fe32e960e80ef202c75a80771f2652cc1e1407780ee3e5405f8e3110163ad45e5c05f042e00e4060808327c63c8a05fc80b1d6a2f2c05f8f22979701dc1f98f9480ef202c75a807707870314718407790163ad41e7913d2d86025c10b80771f3a1974060960f1e4501de1e783991af635e489d83c3267a106403b83ff086e4b74258846e901700f45e58e3123da085c3c291bb17a23e74a598083259a3e4c02b880b1f292f465e58e3123da1e245e6c76d2c392f2e5e68bcb1f392f36a928f9501860fcc7914bcb807a2f2c7c980491786155cbf64bcb807a536ca28445788ae48da5e4c05f2d22020a5e2c3932fa12f0e1ec83b0978364c40504bad807e052c24d953a96d71bfcad64b678e161a325b1c27b06a643ec5904b37833e5442594c2e324bd2c9e1b49296964b0a64028977c96470dc4ba84b218d360c3c1444b1f8d4e5aba09ac1350fe50446088956496371a7c0e695a1043505fe221817e963303bc079829902dd28be207996081c3155c070493f89b6117a416c5db081a20b2474c8e902f605dc6b293391aa123a66b58de702ea4ce46c248d585020a142598c248fb344dccbf8c6a8f8b28bc8f64689885e3202021c6690cce1a246fd87c51a820abc15982b1054a367c02186591bfe0e0c46a954b007e1f6246ad8c107b2472c6808de90a76046cccd47d98fb20282433c52f2bc91a263e286670cb21a1415882af054a097c2f0842f0d12351468f824d0e660e346a583832d5a2f8c5ed87d50e7e219a344c043055e199c158825f018623543448d0719b209346868b1f2d5a642c3ea8cd30f065522344c8d500860abc33382b104be178434286890bea1f1420a8659054a0a0413f803723da47843c487810f0e1bc443691cf240617fc2ab838d11d2380437c99091b7923a615282af071a0264159893f042623a41ff8493094e12b483c819725e2376c6f18d933012360249fc24d04e523a600e927f2eba090a46ac043085a10bc33380c30bc2196446a91df11d21bdcc0591e1006e3362474c6850cee1c5c15282af071a1ccc158825f04fe38046d2824d02a24df459348d58086199c0618cf93242365c8f68789239e5ab46f847c58182010a302c73b1309010e021860483d747b487390fe808724fc15882af0cce196434486850b5e168c2d685a50cd21ccc0f58d711aea35b40218ccf0f8a23a489e88d51aad1f166b885db1a2a00dc8f691e10f12473c59082172c0a1d043a98b528087010c9f790651a2a355cbf4940883d7199c15886890b4619a42d2858d127e19640f5804327de41943e28dfb049636c420695fa8f8b199c32c87c51a8a36cc6e5855f17591f1612a840d0bb618bc439878313323edc69294511a5507ae33386690b4a16bc2c6893f0cb207ac6838d0d1a02095420685db0c5e1f144398cc9133223a489e8ce128a233ba0f5c2af0d0a199c3998669127e0ac432c82a5056607ac6fe8e01163635148f6878121da1e24436991d0bc24bd463b9337081605c458c4b1b855e19a415982b1054a37f42d285af0cb223a489e97df1b6655a4a7f8dca8c0b10b430241eb80b209544a98b1b04ea085c0f54b21b25e355a46ad70f1ab91f162ed8b212536608467741eba5ee1e3c3ca8783133221dc8f681eb1b6a0e0c6c641eb83d6176c81a87c51a96496c47447c58e82609a0f5cdff1a820df40268637046e07aa302c6050f8a2352590cce1007a47843fa8789239e21dc13a874120692c7e6808d0d0d0a19dc15782a519d20e2438c8b628f8b19a41578667127e0ac4132991d0f8a341c6868d0129aa1f4cb568cd88f8b19a415786850cce1ccc32c8b1b04ea09cc1bb82170f8a4bdc3c78783133210bcccc8dff1b6a43fc82f8b668f8b196413a8377055e1a1433387330f8a380258dc059055e1a1439982b1054a0acc3ea87d3133243b497b8c77016237f4700817107c6102c99b8b199bea58346f648d5855e0a941c68d750cce0abc342873305620994c8e87c5885e6662302c7c50cd257b43338ddf0cce647433495ed05620abc132865911aa35b46ba8d571ac2176c202970f2c3a357489687c920ca219443985570b7260ec96b92db0c0a35946b5853f2bed2356333991d0cd257b432c840d11aa36b46ee8de32e1e5874a6a8dc30f9221943e9906510e609d42ab92d70e82181246ac667323a0abc34287330cd20ac4132865921ee1e548e78275085e03141218b6b16c21d346ff83f31b691f1603e893f0cce011c9f781eb0c2223540e582b1055e09943428677054a0a0413f85b907121c643e28b1916362f0c5e68bdd17c20b1c34d8b2896330a0413f8b19059a2c7c5e58bd3180a2ffc180869516492c7e166828104fe2c7c5fe8bd1179207ec182869b29f12c7e140827f0ea6) (ReplayFast.packedGroup 6 0x14000822f21d2224a2b4c411081e421a2b2c5650cd615a28b9c04129bd44eea24961ca26301241d740b5894202d288fc1ef2241417e27498871c630fd47184fb7889621027dac5e123c13e7e3c487f49f3308e430f4101828201dc8c2814f1c6a3e640809255257638da080d2551c6e5a6c0804f9d83765e327cdc239318504062ab829900a25cf407a8b25020214927ccce3524aa38dc66a8cd31c663e6c7cc855f1c7e19a438a861717a72f4cc434f99a4aa3e6471b4a37a2764cf400a8a369f3738cc71b85571f3300fc1d397e7102d3e5e9838be30ae93e56255952b09d13e4e385871126e6161c22a99b71b790d2e14c823906953e466568caf0ea631427c7d61b09cd3c8e331950a9d6b43b42ed87ed001651ea718c1ef0c2d380612591349bff4afcb854dfd8d8e1b141e24cb7a8e611ba65ac669081e0f4c2184581996a32dc3a98c5688a3167cbca43b580aa0ed42c092f924ae4afc22892352755377615582a7033536cec4d80ee862b014c22c996683df12a41fd83ef1f69074e1cc8f3b03a6155c6fe831503a6155c1cc8f3b1b663d0c0f782371e6e0104bb9912483df0c5400e991a83a70e6479d8db31e86074c79b9125102a01040f797329b3f0b5c16f81f083df0e6479d8db31e86157c79b81d383a607bc1c58d9f1d4208dc6ee41ef83a600c400e81ef2cb207c26f3c1290fd936ce1cc8f3b1b663a8401f93d10cd2155c0e983f70c32185c6dac335071536ce98d83158716074e6d983991e7636d479b831503a606f4136911e83a736d479b81bd1bce36cc18a83991e76074c70085e51e8a19944e389370c2a276c1878f39047a37fa700cdb307323cec6da8f3700820e9c40a876d037a447c18a8267267d379e1cc8f3b1b6a3cdc7a19125102a36cc02097329bbf35e411e99c89b670e6479d8db51e6e157c7a186691b6a3cdc1cc8f3b0abe3d0c2ab831507ee35546a986171af236ca6dac3151b6a377c6f38dff9d420e64b6b8f3a9bbf0c546da855707323cec6ef8dfda5763a826efcddf1bfa3d0c1cc8f3b003a02a40a0816729e2056c79c8f3f2dc201da6fecf4706fa4c6c79c4dfba90245326dac3151b6a3a846ee8de7846e36ca6efc0c51c3937761cc8f3b07363cf4018801d03de084c1138e1d0076017c49680830b9610ac3bb89391262203c24183a49bb735e411c99c89b7b08e4b2f4db5806200746cf81f1053236ce79c837d1e8d367e1cd8f3d0426089c9c18e1c8d67162c35886b301e918160b39606862b0c543338604862b0c547a1897b0cc23d1a18ac9291b3e0c543024d9f87ea0e641ce802b07da35546a998ad1e7e367c4b78db18d5a117a6cfc39908963cea18ac31507323cec1cd8f3d07ee35546a9823d047235e47508f3713064e1470e86630c2e25ec2bb801d004a3d1c3a7897f07be17046bdd6af012918167a28261049a250a18acd7b062a3d1c1c586049b2707c46c0c5cb12d9181679c837d0612259418988cf0df63cfc37c8f4302be436c4c2873d0cd225ea18acf471e7235ec37d8f3f06fa0e2c18a89652852593218acf391e8e0df41c589571b0235ec37d8f3f0df23d0c1cc8f3b07ea0e7c1ce82eb1b0a3a8401f8315028213a422d93a122ae18126c2c23b2c6a487c3024d819e723d1c1be838b12511816302897e9af73d1c79c838b06fa260a6bcc70b0e2248726b0c4950dee4fa26add2952565354610b803917b933a6a9591f699c300fc38a98250c2d145e28b95b490a707f4315885298bf1254c1e4c5d896604e2616c25728c130a687f886510de43b43c5947b00020282612c15f095a41bc7ff819a983701bc1eb8094817f085c05f4c118dae0bba5ffc41107fd2f8e067805102d60a6422980f497c3104425783fe96cf19a42bb8b670c352b1e2338540957b2af45518aa70e8a2a7a55ecabd158e1d3455c4abd8e8e1d7c55e4bd387f24fe4a2045458d2e15125e8c04129511a7601f8be28c67102c12a87250c65163e03c85a107910c6e12695fa80ef01dc7c78be117a23e545e98e3100be01dc01d8bff1d6a465c9c180a1042a1e043c288192376204404083a70d3a0c6c23d97ff0b1e0efa18dcbd31c6200ec5ff8eb517a23e54050878510220e9c2ab91bb232e110c02f80771f1e0c6cc018f9086372ffc75a8bd31c6200ec0508bd11f2a1e1440883a70aae46ec3c088190f121ffc9c191970886017c03b8f8f18223e5cb52968907c63e64bd49299285e0a1c0a086f1063609b48eb4c11a6423ad2607c6ff2982112caa24bff97fe2f447ca889b0f1e1e4440791bb103a2f4c7188bd11f2a101c01d96a507492f4e06280771f1e3ad45e98be1a5363e4a5e9c03f01421e048768bd11f2a030c44d8f2297a301dc7c78bd12a4a3e7494d80c3018a3e4c5f08f2297a32f4c5e88bff81823c8a5e8cbd11f3601dc7c78bd307a638c45ff8f9d0cce48fc7cf86611f3e2e6411b8f9107160df49284bff80b219742ed92f704aa57c43c787951332473c30082750e823e7a5e9cbd11f3601dc7c78eb525363e4c8cb844b08863e5c02880c707a63e7c71891ed0f1221b4af195951f3a555cc2286f11f2250bc0b58a3697a301dc7c7866907a62f447ce8bd304760304791825504c22d725e9c0771f1e4a6c7c98bd31c612f461e995cd1797578c063407780ee3e6c5e88f9d0cc617ac2098bcb1f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc484f492392520c044914c71834a068c4b94c3187ee0fb436282b9057a1b0c8f14c17919e029c4944bef914a0e2c1bd897a976b0fdc2bd8ef097634e840794bad80be173c2c680a10f021e1440c91bb25a60efa5d5c4650856262a5d2c39f07320e746e88dd52c352e768ea8f709347269c4d588b5873a0e6c244847d116a564c4d14b4388962eb259bc8cf12ca0c2c4c1488b801a002487590ed1115079620f8099096266920ecc1d903ca00ca0f4c0330a9a07a40e4406b80de01ac8fe4b2385564692556d48f1e092a66a35848c94eb6434180830f1531269633a98b8933f00bc09c8329027d254ea02922e841714cc10548a189c603ac273489181e25f3c076488b82ea2692444c4032b8513d627a8c78901312c4aec4807900e20245da87431761215e1258f6e90131d243ad8bbe900f2ee45de8745175d1f8e78a8ec7028e3b622a6c39f0a991f7e205849526691dbe32e895304aa0004899471f906a123a365c3cf26791aa604785248d2b1b743518718870b4544242848917450d764a88753129d0d36259841f32a10b2621c845e851f0b8c07186ce81f71a7c0fe954c81c71a3c35486a5182e320c07d82e90592310c1478b43069a16b464286bd03f632ec5f781cd058e09ec1468b1b0fba01f40718122869b322c1478b4301f60ba41648c4319760d72181c7df05190a3e3548c170d46324407d82c918860d34174868f06060a3c0e5808f33990c0e3ee885d06050d3617f830918620d8c90b43038592310c07d82e90d4a320c2e385b519163214b32838d06ca2fba164c6a519061aa460b86a319220b14187966905922c043518c910d52305c18782c50d4a320c3ef8771100e22845ce83031686171c64587572cd6229459b8c3106522ab2181c7dd10ba0b2458080fb0d4632443548c17058a1a946418675039a09b464585ad190a1af4ae981fb076e2d8cac980ff18f10b2607d86a9182e0b1417486a5190619dc3608103024601f4164869316850b265918b1a81f70c0c6218a2d05922c040d180fa85931a9c638867508f631e408e84851901047608798a681f71aa460b86a718e21a8c648951d0fbe201c3f1876f061e0b243528c8301f641fc08e87571916171c2d68b43190a073410a86bd16c50c0e35486a7173a58ac07842d181ae323c62182d106060e141a68c170d2a324419f84df133e2eaa34ac34d182e0e141818c8f18865d840e5869518620ca4053823e8d2b1d4cbb081cb0dae51b42fb80a704850d361c2834d191d0e1618180d7191e310c1c28c910e3e305c3a9869105a21b2c3a98691155a0b44445889110ae202459b8b010d2a28b40728c7109865484ce286d118620c949fd46958ea60b444488809166e1a54580471f991e310c1c28c910ea60c0c1688baa8d2b121c24091ab18e11a4e1728a74870b0c0c6478c4305a20e14645875d0d262eac60b469397fe09b45a14385885e035a181cc43191e1a4c556838519220c0c618865517de0c3460b8bff04ce2d0a349cc8f1886035c1c28c9105fe0b4426f899f0d2a037460b8301186219543718bef0e3e320c5d28b4322e2322c349888910ba5994642820505ca0b44349888b0fbe575c04781cb04551c7e30a871e8d2b323c62180d7145a1a546188301250a305a34ac3851922137c14086e30d29267e3ae871d0c26322a34ac38519220bfc2438c7109022cc43568c790d8e10dc2b8845e870b0c441878aad182e0d3606e92851459035e64780d7182e32044cf8c810906039463840d7991e320406b848318e1035e6478c431902122451692e30d2a0b4414587df100e035c0d680df1559035e62192e30ebe0b44a88838516020d341a8834f17de30c414080b922ea035a971c30d155a12242418a2d01be31c2942c0eb090e31c28d5c43f18f12ffe19d997a933f1224516435d84d22fba071c0f902060d743f340d79342267c241848908fa31c45168c792d821b1c083843701c6035c9ff82c1328a533a5d2cc17039a323c5d281990ebe1d74640842f19152e969428c91060230c45ce865504ce2fba591c1f703f22c8c5f74a75820629d21aec35d16011646166854303f6073434f82890fba1f8442e885910fe16442b182670bb6101496b96ff0c01277e25384e693b303f43f347a58f4a592231ccdb92a1d109ea0f80bc802f18e421380168ef314145934475824a068403b4427812e0da41c682e305564414216842f084e11d433387330d061b9c37292fe8c7f230446381cd11bd11d65938ba52f561a0c37292e308ea289200bc369071a0b7c31c9105085a005c31f8b27174a5eac372864113be1de4012801d012a031a31fc369220a18e41c682ab05be0b8c21680170c7e14542178a248c7f18fc1fb95bc8c7f10bc213851f17fe0e7431f4017803e005c04a89d88c7f55dc8fe4639a7d20da41c691ab055644141c58333256618e439a851925ea277a31cc63f0c721cb49128196a7d30da4882838b06664acc39992f50dca1b9c1b4838d23562ffcbd553d185c621f29d5c2e30d9d4ce6a5086caa5ff147c1ff839b23f94bd6017801d01d94af621685d29b3f48742bf8d9ea5670b5c1968388a54346a4b83527f8c9a083432952738bd6198c326525ba15e469c7e85257b04242d291bc53b30fd47de229845b24e5477e1be97b4a1d30dec0a796309127092ca69866b8bc2) (q (ReplayFast.packedGroup 6 0x22fc7e3817702ea3dc405e90d30c921884476872b1152223446985b70b5216cc46088df2cc6239a5d2c399065e3c0c6ea900f1ba205440a18bc9212a3f1c90e8ba508b63d925f7c39b07324234197937b1e052f460498399173a42845f7832f1e060e6c8468bd126f63dc25f7c399065e3c0c6ea900f1ba20fd401583ed02a2050c5e490951f8e47dc5d28f6497a30cbc5f7824307323c0c84f809301461e148dd8c1717a20e641978f0307364234018801d259a084c8a94c178f1221b43c085e107322e748508dd5073642346e8809307ee0fd41cf839d07da155c2bf85ff243a196432691570e5a426c83098cf1f8d2fbe1cc8b9d21420cbc7818dd5073642346e8809307ee0e7411c8d790cc6410c30b803d23022f249bd80a51ee21e148dd992317a3030c73f4bc987320cbc781900f07ee0fb40a08143244a3f1a5cec399073642340498bc91cfe2f4484f8239208658743b6879501862e725e8c399179239fc5e880c31ee12f461cc832f1e060e6c846840511252f261cc900f065e3c0c1cd908d006e50341cc832f23da3c0a5d6d1810c2d0dae031939081270dac452832f0716024c76c837b1706031c70c896d0856017c1cc832f1e0600ec76c83f5073a0fb41cd811b266655544588f1b0ef6564ca6e92030a3e3b1c0b897b297070f7c1978ed906f625b2049cbc907160dac4528bad06f613cc0498bc9114a0dac5d6837b09e6030c0a7839904d22e0c7b8937921ed2e0e1098659003a00941f6956b0f0e480c1ef8b83086113ce1c588a5175a0dec19780c712da2eb41bd814f073200941f6842b12e613cc1098bd11cfe55ac8cb87890f0e473c901826f049202f40b8976c97a34edca9c44f3975a0dec215814f073224241348943017223cc63884f31cfe00dc02f91c12a7113ce458842b119e4fac2ab88f3121225cc1fa8031003a0e741f6839b2b2603744b8851f12ae07c427981cd20ad2eb632c839900620074807803f17a239549c29383333a3fd48cb82130aae07c49d08bac97a30e64807803f0186305a5e4c8a5065e0e2c5e88bc91db12f461b5839917a22fbc807803f2ad61e148dd8c310186395402f9197132e02042158485137930c61cc900f007e305e9df81d297a30e2c452839917a2403c1bd92a497a30e2c1b588a5007e55ac3c0878521da46ec8cb92a506f62f4421680c3085e39544c7805f233d2f460e991d50cce40b21b5c8a5073640641b5838b17930dec9528bee86d70e6c1978f0d073242341b58f7924ae0e6c1978f0d0732423401f9019114a053c052837b06d6031c7bc878724061e248e795890736406400e802504260f7c91f8b83812a189e29495f886d70e6c1978f0d0732423401f9019114a053c052838b06f6233c32c878724061e248e78de51bc6030c744862717060dac1224b83873640641bd80c31d120cbc786814f004a0fb405e81712409189e1cf839b216a2e0c4a182690c4e24244bb8bb5840a168a5c1c39b216a1974859865907ee0e7c12490d304de25dc10b8625209626142bd837304c6185a049c09312110dae1fb83f500560fb405c823f0af64e541b586168d6715ec11f436b8caa5bf2197c3f7003a0cbc359836b071608f4c828337130f19a430d46b3865e1acc11e907e8d670cbc98d86b28fe719a45da46b38182031460b839b114a0dec80c8e5503a600ec1fb83ed125a10b449b826b04da24845e4826086d724a43f9832f0cd225ec5da86b307ee0fb490f913312ae261c484826912860304130836b2371261e93382d9291a185a3f9c6b3114a24a43f98909060f029c4b288cf166e0c1ccbd89568fe70cbc4b289290cd225ec35988a507ea00ac1f6802f04d2250c06080a704c2233c09e8b3718620c1c8e48957028a054c13f98ad1fb11ace98d832f8d66181406086b3065e261c5e883f5005e0e6c4528929014e1fcc09e948105d637ec4c189570dfe079c4ba85fd12f610bc2739277297e42a23f9c0c50d660cbc5e888a51252029c46780c1182e0e6c3f9914d12ca47240a28e431fa23cd402c98df11351fce359832f17a2229449480a7119e320c4848b370fe64524479836b128609a44bd8b83085e06844b94c838d660cbc5e88c83114a24a40ef89572266259418380a7119d44ce45280a71bf70fd401788cf062637ec4c14c838c0a1aca197c3f707ea00c400e838b2c0e08dc1978321066e5b3c0f982df071a0ae415783690dde15fc90e46b3930e1acc641838a990b0b7cce646b38182305c062898717a20fdc1f6839b0d663fd48258e651eae017c4b6842d12f61974aaa969120b51ace60b839f07320074017855f125225d405386b2930f44cc82c8c17018a3a6c4c382171aa256046425133818a3a6c1cd90b300be305c8158bd10c0a0e2c4b680c1085a3e2c4bd8c8504d2637c87b4c8580760e6c85983f707da2f245ee90c897a32f44642860511492f465e8907f990a22925e8c01d17a2646a641c0c5182e059c0608c82990b0dec5c14bd1818a305c12081670182320c82c8e9b17a23e2a641c01d005e0e6cb9b904b1cca3d5c02f889b0f1e488c3c84c17818a0e6460b80c11ee1305e1cc8e7f201e0e6c846805f19063f1cca48791237640cc8218605114a0e2c1bd8145182d320e1cc839b211a101c02f83f5003a056ca76938b015205c417592fb0f2246ec81990430476) (ReplayFast.packedGroup 6 0x227e3838857855a0a9439bcd7907151c1e049891b2282198c38389190e761d4448e891106d21cdc285890f10fa0b8424088ae8e0f024c8a0891b0bee0fdc2d685b905c6245430e89130a861a5c2b08859113e1c1c42b83888e0f0b8c17f8333063e230448386d70e0e130c92f890ca283246c48b874f0e7a24649e8891ca2671d4c3ac89be8517158442d87710515215e48a8399004a0fb41b2836906ce241448e8657017a18ac42b51198552450283fc91b0e82247277bc50b08d935ee36186dd24392c861628b209907266c4ce873b134131c6126885686bb0d744a1492d925a1d44214893098632fbc48d4c17929a253c3a7895097a32f444e94bef92121d4c48c4bd193a21d4c4bb4bc992da266c3a9899c9757024c8ae96350dba13ca5d2c32f0b7e35ea197c32f13b6275c3a9897a930f13cc4ee874713ad234e49e89370e8624e2279c4f30e961d744f145c38b861d2c3ab89e48b8727743a089da89e726143a1897e865f0cbc4c1874f12fd0cbe3ae875713c1074e3ae89be81270e640e9900f09e6427c6ea8dd101260fdc4c388d283a713cc5d281d3012600c41978bab1d3640ac469938505fe4164b2f91190532170c2e089590596266a5d5c669065e00fc04983f70c32155c9e7956b065f13cc049832f07ee3b646a58d4f1e3e2eac30d8d7911a52eae19784f30cd23c7a279cba503a60cbc1cc84f31e063b6470c803b2d2e0cbc2798ba503a638641cc8f0329263ba40498031065e3b64b2f88d289e72e940e9839909e6403cc738e7e89e7024c496803f174a074c05092bb0ed61e142ab842d237624dc2798bc917563fd25e4c03f174a074c5d592c91cc92eae04980312cbd2e961cd901911a637946f1809307ee0e7c1ce8ba521662d9c8874ba587360e64846901911a6024c0188ba50aae157cb2f904a974b0e6c1978f0d07324aec84641d3865e0e641cd81d31e1a423401f8ba520961fd43c48bab2e6a42ca5d5c39b03a640644698de51bc6024c1fb89879af2261a5d2c39b03a6024c80c88d30062089c88c4b9d880e224a5c1c79d0f9254d24d3c2ed0261234e04989a71149074e46981d2934f0e2cc8c48d3812610ac496432985be32ea0e9c1d31706269a0e9c39911a6403c19483f50736030cc0881d31036420cc29957e97070e64469900f06524084990852b101a409c1fa83ed018628d40e948d386520fd41cc83ed0186269c299853911a642547c090bb007e28d4aac49a7812624c2469c3f5003a00941f683df0862234c2e38095163e46d427148d391a657fc39548d393361f8e23e898a8e5722cc244899a8653234c294832f07323c0c39583291a9e352c1fb83f500560fb477b87e291a70cbc1cc8f030e560ca406188d31d65237e250935a91a70cbc76c88d30a7e523c78d48d3865e353c6a58ed907ee0fd401583ed1dee22941c5837b12e51cae19780c31d661cac76c948f1e3614fc197872b1a9e352c1cf839d0fc6586cc0247e3914a0e2c5c1472b865e3b6478a853907323c0c2258399065e3c0c04983f7006200741ce88d308be1ad435686b10c3a07cc78f8ee90abe24ca194cf151db23b1c3f18b9c81271cac19788df1e2a3b6429c832908960e6c78688d3012638644cfc03b30ee4b22469c9a708562622049c72b065e237c78a8ed90a720ca4225839b1e1a024c1fa8399003a0e74017845f174a4f4c08a88d30fc6267c7ff8171043a3ba402083a5227e203423290ed1e36526c5e48eb291a7237421588d2974b05040ae8ec7173b56e40618eb291bf024c0b5832f0e56024c1cf839d1a9e352cb0d83f509ce0e6c29f846d07360cbc786853f17563c6a395c0930e56237c22183f5003a00bcc67815d064a03d246fd19706512236ab58785237600fc964472b8e560ca446f91970186110c7218b9d065255ac3c291bb007e024c00e802f1119237e194956b0f0a2044b398329007e55ac3c291bb173a007401780931b6604549a583f5073e0e7446f8bd11a223a446868ba497a3030c39548df86522e7446f814327ad2f260c5899e973b0e6c6f28de30652024c1fa839f073a465c2218b9d21522e96b0d98f0973b2704194472b87361cac1949197305e0ca48cb844307361cac7bc8de51bc6237c049839f073a586c7b2942f24b51cae194956b0f0a204401f809307ee2e746ba8d77174a35e4334872a974b2e7446f83292ad61e1440891bb007e024c1978031003a3e2c12183a70aae2e943338bc9132e031c2fe8227133a0cec0f84bc987be4b247174ba584c23e34126865d128e10b44a64b9da7920ca24cfc3f5133d237e194956b0f0243b41cd901911be226c0e948df87364064194956b0f0a024c8dd803f003a00bc8cb844301863954446c05f010204546d9472ba75e185a194c093174a0e641948bef1ee10ca61cc8b9d21420ca40498ba5065e3c0c807839b211a199c39583df251239fa395c09300620074012802f14fe265c05c8333128e09ac4b64329873200bc1fa80930e560ca409f8fc717a21634807839b211a22347b8954f231a6522446c399173a428401783f501261cac194813f1f8e0ccc5e8900f065e00941f680bd0c9218f444688f712da068c45988df02ee426a46fc3f507da57fc293488d867e0fdc018801d0b6e16a4bb491ae8e572f440498ba50732403c1fa839f004a0fb4017839b0272))) (q (ReplayFast.packedGroup 6 0xb8494e935701e5079e30780fb0426024c1cc81e7072209c438386c305a625ec19782690cbe35e430a89432f8e372a169c0fb0c1e09c44bf82d30d72024c1c887070bee184c3088663130625d446287510d2223cc4b9862b0c7a661cb2389770dd2142c0fd854312ca25c42b0827d06b118ae1cc802507da20a44a142718c1e09c41b9c5c512d909c636081e7072208e430780fb12f609a44a1862b1af20dcc15782b104e118ae307809307ee24621c8c60f1251079e30789290722079c11f435986b2216407f87ea851725fc3a8842f12e5079e14581e70caa18aa31ec39f073618f486946558516183c07d85f701260e7c1cd86150c2625d44bd82690cbe24544a181cb0aca215442e887f12ee4354489428b81f6084c145823f0723183c07d809307ee08ec1c8897b04d2250c053891512ae195448cc5bb0c2d19561fa8399005e185432a948112ea25940e6982a922b024c1fb839f00560fb413f9635065e13cc30a8bab0d864e221c8c60f01f6024c1c8891512ad0e4630889750c2608ec1cc81cd072240ba48ac60f0c26260c11d80932c6a361448a8663118924564b283f5073200bc479813f014e2cdc46781251f5d244e9d087068b7725b42dd85bf065d1f1e2df899c8c570fdc33486168b7716ec2dc8bc88c1f183c1bb80fb0426024c1cf8399003a0e74012826706fa0e0c1368ff70f8e18ac489857b0aee3fa48ab82171c922e9400e80250b76184404a834301ba0d1a489c3991b1e0fdc30b8ddf1bb6198c7668fe912264032315c3830732363c1be8ff70b8618ac3318905201a16e46ef8ddb1d9a3fa4489d0f90fe9244648889e50e9a270a488c7590e822712460c7590ebe2782457d13313c21d7c4e147f3803a00bc079462b8e8e18ac49e460f81260e6430787c7122235e23e3c3831b210dce1cc83731af233cc10b8daa8c1f024c1cc87c706fa024a2e4c47913610dce67782171b510a2e018801d0af607c2138c0c304b903ee45780fb0d461b041fb839f073200741ce802b07da00bc88493a1236a0a9494e976481f71fcc45780fb0bee024c1fb839f07320e741cd860f04e2546486a83730c32173ca84865517fe0a2c3af875d137a142c4da8479118226a2145c9c913a225a44af8543058a0c0434f828a84e3024c3f9860f04e213cc4898915123217244cd49158e8e24742e489a092270fdc30c862b13ad183e3f988af04e2024c3078987115e1fcc0498399073a1b0c36e918112230e0c6c747f384e21fcc494490d8b9225b23f9c271121222bc049861312f624343f984f2921b09c445789090c2625ec07d809306e6542448687f312fd24361cc839d0eb625cc285897108f225bc460c6ad127d22be1388093118222ba482c9e30e822782457c2710126242448d8c310eae245c2e2890a81f709c40498399004a0fb407d8909120a22bc48d907f0eae1d6448b89110cc655e441448af84e203ec4848905115e09ac48b48af81f622ba414c0bd18e11c1e4bf84f3130a560c4bd462b8ea61d1c4f2861313b903ee138809301f618ac4a1870710520d72383c0930e0e255436183f707da35e4157804304c62534328875d0b6a253a383c74b0e8e25342e3894e8c5703ec138809307ee0e641f6890d0e0e18ac36085c71af2194c1268dca8e0f0e6401283ed0d861c1c6bc80bd04963572315c39909e6244c4bd89850086198c2d88d7912ee18ac6e6470787ee0fb4361890f1af2198c32882b10e0d244e27989130e8e275c309893892272774309893c921f0dd4131490d84e2024c1cc802507da24344148c71017a231446989e10ebe1d1c4e1957913c9234e04991330ea61d04abc89e2918b024c4c1897f0e761d444c2957912e503ee138809301f62306414832f0b922f22414c3f70b8e170430b43919306029c59b8dfb1b0a255a183c24b1ed103ee049827101f60e441838829018a4a52183c0fb24ce024c138839107320c1c4608ff7070624a2460c92306fa2592183c093060e0e644608943049603047ac48c181260e643e347f385ce4422183c37d060d0e461fa8399004a0fb4017823f1182234c494893924ce1d7c3a3875d126224f490f90f5124a04fc05e892330563d647008eea81f709c404987f30722089c33480c707ee15ec30c997b043e072c2fb8399004a0fb405e870701f6227e1be87c787063fda07dc97b12ae250c4ba80fb12ed1c1e1cf83ed0736168c2db94bb21ea541a1c8c57b07ee185c2e485c7179109c604983f707ea0e7438382df113e09c41c482b9055e0da41b186ef2302185c2e485c7190509c6383889f11a60ddc04983f507320e44017839b04720ccc18f813d0f8e40e47d08329121a410432f824d0bca10141388941118a379c3e9490d87ee0fb433186510b56185a3e3c90d0e0e227c469831f047a0b7c1bb83f707ea0e641ce802507da0e3465d82af06d20d9c37780bd2302185c32c86630f8e3c047008f6e8f8f587412687c6921b1c1c16f890785720e32469c3f70c3616f4ce4489f8e0e0b7c04983990062007444f8389066e0cc419a990511a6196402186630c1e35e40f98dcd1b56420469648d391821c541cc801d11a664cc6bc48d38d86234a460c3f70b8e170430c489f85720abc39b47078e0e227c457c6131205227e44f891d0e0e024c48b87432c9e246244fc89f0e0e0da41c483351205) (q (ReplayFast.packedGroup 6 0x24c00e802f073603d407686ad2d820ce426d833d0ebe1d740f989bd0d861b74021921c867b25c423e8972867300940a0801d005e03d4146c6ad07320e7422f41df804a050407d8093003a00bc4bf81df051a136c07a809301f60ce44bf43278d5e1b8c193871886730e6419c889e851b0e641ce8db100561c74012828d06730cec49c428d8282007401780f483bf050400e802f03e626fc36186dd0672010c90e86ad230500c60ef87610e962712012c031051a0094049839902d6227a0e9c33903a626f219cc7610ebe275a0f9c1f3138a1d1c4df41f38ebe1d344f141df93ba1d344de403181f624a4018828d004a00ac0ef816d0485077e018802500564342018c025006200742dd81df0672215c19e833f03e50ce601285bb03be0bfc07d89750672255c34f8567117e25fa19cc3391251077e07d85bb12ea00ac04983990fd6260c34b88572a961be4494885b12fe1d444b9856703be22b44bb85af12d922b62c684290ba5159e4ba81cb006200744ab81f12c8a16c43f0897710b2150c2b3485b8fd6215c2dd8031003a4e84b2d485781f6024c19793a110b51fae146802501f600ac04984df09c225cc4b787eb12f61d243ad89850d2a25fa3f5c0fb06e6120c4bf45bb851a009407d802b01261fac2dd84df0d561c644b986dd130a1d243a2897b0b7225fa3f5c0250fd60cfc2ddc0fb0b76024a3f5c0fb12510a36012828d01f61fac4c1802b0e3a0cfc49447eb8732024c01588ad10ae417407d88c70fd625d46c088c11211231e1cc8093005622b442b905d0de203ec197890d01f6024c3788bef118216ec4ba48c1839a24a419c8956915b22b404986f101f60a2e145832e917f00c400e85b90b8e5da2456c6f1274203ec42dc093006200742dd8d92851b0e64049802b051a0e0ca8d4857a07e1bdc81d47c7873a0e6c77b4707885e26ea146c025051a1c1c015871d067e024c49c875f0eba24c421789368e0f0a3404988c11386024c32bc0fb0cab0cbc2148bc8851b009432a86570f8e0a3419c9634851b1f1c4b082c50e0e258401587eb13961a7c04983991236073481f899d051a17142d987dd13b6274c42e865b10fd20a6353845e8fd70e7c1cc858a8f8f1f1c018801d274207c4383c5cb1339195e32a893a8b171a942c54655804a00ac049871d0d461c5c371833d067e195432b870712661d2c19e87eb12b610bc4ae47eb8e960cf419f8031003a1a8c32b81f305fe0e64162869f0fd624dc49285c7120662ec81d82890bc21f74300918910d6548c89395508fd70e64aa589368e0f0094015871d067e1a8c38b86dd1279195e1cf83990b161704b6746558d4600ac38b871d067e1b74049874d127918fe35186dd0e2d009632a88e7004a4e844634025803a00bc14380ed0caa239c01280fb119e00ac0498399006200748da96af11d61a943ab88e32a96171c37b81f10c7e40ea32ac0fb119e024c3af875d11ba10bc471402581f6233c04983f5073e0e641ce802507da00bc315865511ce1d7c3a3875d11ba23b447186c32a3243d436e8043017a04e445f961b243a436c35788c9118e0c047d78f5902ea3fda32ac0fb119e18ac0158093073e0e74360865511ba1d843a688e311da010cb0d86948cab03ec467862b236a22b426d88d707ea0e741cd9855055647f423d88d88c57024c1fa801d005e23ac274875311ce2c7ccc4460f88f626d21b2c9d713ba1cec4ed42d38e8a275a0f3c36530d103ee07d8093003a00bc1c581e72c560cb419a82d307ee0e6401283ed06ca0da41b38653017a31c44a689550e7a25420f3c0fb0056024c1fb839f073200941f6839b03ce0e3415a836506d20d9c32980bd18e2168c4a6895512961894330909c83cf0e2c07d809305c60b8416b8655127624e43a7893681f700c400e81e701f60e2c30780a9066e18ac15482a705be5854217802b01260e7c1cc839b04e2199c2d187332d2a4af2315c09310fa1842307c38b03ce18ac04940fb803a00bc3078cbb05c20b5c07d860f19760b5c17082df0c7a00ac0f3838b01260e64018801d2c2a24e432a893b0ea21cec498893d330e10a4b4a85d28cab007401787068c1f00ac0f3838b003a00941f6802f0c1e02f41b3838d220a0b5c32a89390cae24ec383c33701d9195e49680928cab0ab402183f707ea00c400e831f066a005c3778d9f0485183e0f3838b0126183c315c335002e184621782708c1f0e64490866718e1079e1718cbb0b5a17141cc802507da21f41c6865706ce02f40f3456181da0b8443e43918a2625f21acc36504be0aa41c642d3a58a0e32138c27105a6271439d89c285a71d143a889e484e327844f1873f137d079e6388946805719a40f383f70056185c2bb93ab07ee00ac30b81e701260e74138839105a60d648c042d385a60e2a1c8c1e707130abc1c6435987ee0e641f682b9057a55846e6825f049a305a169c3f70c360c7c1fa887d0ddd09c61fb861b03ce007401782e105ae03ee1c5833301d900ae0f3802b10ae079c07d893704d232ec490402b83ce593c0f38335223203ec10986150bee024c1cf83ed0736173c01585a329760d94bde92b3058609c416989cd138e1d0c4e442d3839a1a7c2b2885b0ee20a32138c95d12be1d0c4b1402b81f6084c30a94e703ce0cd41fb839f003a00ac1f6802f06d21b749598389054a) (ReplayFast.packedGroup 6 0x24a0acc42f132e05642d785c313350d3e36b834f2359170e049875d12da16ee16f887c8b5f056417380fb221226720acc1590b1f03ec4ce41598b1e266c00e802f236a05645d8458f885e1b242eb842f132e024c07d875d0e8626744b689a10d56159e1b48d7b054a0e322b1cd7b0ac30a94884454384fe1abc34641d3829201da018c1d312e625fc3ad897a805700ac01889728a2f0d944d195ff09061722279c6ad0d460d92169c2d30e921d0c4df42d385a626f2261c6a31af510ce3a1875b13890fde1b38103328d0d964d18365090e12144df4365916e0d9445d43f5a3fa043c2914025804a03ec4c140f981f603e44f24399858e2c6a1c8ced10dfe3b2a127c14d049d0dce1fc915a805714a40154365890622d21aec14311150d4e1ce8be086a305c4474433d8d86228a0f9c74b03e50ce62019752865f129ccab4303807e0e9a177c56f27450b3e209994084b3096483942c587b644c2151c43d0a2d0a7620c858e81f71bc407d428f8a5e63da145c2a92ae909f601f912a84e3197ccac424fa25a4c420fed863255907ce32c997c83bf051cadc41818812178a068c3f901a103f60a993a881f703f404980fb030224e43a8893081fb03f404980fb030209c41b4801d005e58ac9598560824b049403b4181885603ec4cd8093085e1d3c4cb40fb81f610ac07c89a127a203f207dc0fd05c6024c07c818110fa03ea0c0c0fd01f24f442e2828e81fb00940c080fd004a10ac4b64181812600941454157830201da07ec97301261d541b9897a81f727743aa89c481f303e4049872301f618441b240fb8e861cf44f040f9812603ec07c80fd02b2077c9d081f312c21a84ca18157133907ce04980f901fa05640ef86990e7a03ecca1899702af172c2d9815683bf26bc39e89a882af024c0ab89cb13b6258448d89d3058e0734312887f0606217a0abc6bb0e7a1b4c4ae89c7122e273c13d82c7039a150c0ab95ff136a10cc3b987dd10aa0a2437c856282af110c3f940fd81fa1cf439f89bc81fb276c3a489c281f317144ce85b901261cfc38385c501261cfc07c898f02b2262207cc0930e7e03ec17186bb073a0e6c4c785ad0b8e264c48581fb2742256413d82c7039a03f44c591fd2bfe5ebc07c88b311ee3d841b090fa81fb073416386970da610cc07e877105120bfc1c540fd8a861aec431866d10a609ec13e894712b2259c18e97bc81f71c8c0128093130603ec39e833c804b024c1bb80250e4603ec21785c2804b024c1bb80251792009404988af06ee10a41974025804a024c07e8157085626720c1c85d10fd056600e802f163e497c0c191be81fb00942e2899c804b024c3ac8159049e077c012815903fa07cc14e84290c7a26843e399870ce21b4437496af0b8e242c4c489911166262c4b38993059a07ec34c80fd0d7e10cc13e834f2b310a760f980930eae0e7c1cd85c31352271c3e390d50d32265c4da89cf0b961afc2198543122e4e844ae827b039a2c843ee87e10ee62164379856283e7024c3ab86a52d5e16e42e189a911721f1c30741df804a0564049875703e60a740fe82a303be170c21489a083bf024c3ab83f707da1f1c1c8957903be1b4421582c50b4e16e432842c58c42265c48589891322262c4b3863b0d3210cc13e96bf13250a8e2e585c7132d0a760498759053907ce0ac80930eb207cc14ec093049f055c2e2898e83fb0e641ce86a7030618ac22f41f3885e056404987570b86253447e87c7136a1afc07f81f3138e1704133891683e7024c3ab89970b96245c9d082cd03f225740e68b6283070e641ce84dd1051056604988af06ee1952012c0930ea60ddc00e802f02820c440ac832f115e07cc19c818301da22ec9e980ef053a06a44b4834f03fa23fc1ba85132a2600920fec399073a04943d284bb08bd060e0a0809302b222bc0f9833906ee0cbc188875307360d4447f819f03fa0d4c07296c112be0fd44db827b058a59544b486bf01fe1f74374897d0fce1ea4cc384ed0306093c1ae41fd833e0c440a0801d005e03d44d5829d098625a41a781250f4905660a0801d005e056458f93a101e905660a0801d005e6622012cbd105de1af40a08093115e07cc19c8377065e110c1888753004a0e7c1ce84bb08b6455c4b4827d069e0fd407288bb059e06a43d2812511fe234c21f8641136e0d7407e81fd05461e9c8cb815887eb0c440a0801d005e257c07682c52caa1f748c48c1111fe0d461ba961685df1af404981f3115e0ddc197875307320e7422f91390d6a5454cc3895f136e0d7413d82c52caa0d440fe87dd0fce03fc47f81df86ea438a07dc911130a260c39f8972805700c44c2874912f5009607d802b004a050400e802f01ea2c7c076415782ae276c3b089c282af1d5c3ac89bc81f74e84015c025028203ec04981df09e625fc4c1873b0ea226144b9833921ba00940a080fb09e6024c0ef898312fe1d444b9873b130a0ce40158399065e552c37b86f30df2055c47986671189055e4b2814107ea0e6409282ef1f5e3efc3fb834509d21e9c0ab819d01ca22c2279c09303be195c457429d873e0e7486d829d22ad0ce61fa802f027a0e4409c41f3920a1d4c3a389e483bf077c0f980fb012609fc3578d7b09e60ce44c2874512e60cf6217897a86730e643a3889f04fe1abc6bd833b127907ce012814101f6)))) (q (q (ReplayFast.packedGroup 6 0x49e093822c93271d6c551499190421dfc819498f8a661e6a2e2c2af0b89055e0bd815692ff018c4bf498b87de2c9c3294989ac72185a0ecd3b103b1261e0a7937a930b05541f348a391fa228a4c1c3830a7606d24bfd81b270125eec9c94e900ed25de3bf8817286925d61c1853b18a125ce2c684031b4125c61c18275285606d2495c151125525be98d93568e5b1cb42a0496d819e033425c4969813603340194967b32a19422c3c23b0b0d2596656842b190d244602880f331da2442413c8270ef5161e2c3911a92c708e488d414b8296040234fc6e30d3d258610785a292bf1be4935495d82e205d48378fc292b722d4079461da6e6117422a93cd0b0e18724acc151029e41d24abc0091171255638a8f9892a3116ca20494fa0de5674a14494d97c65b54baa97569297116442f8f96928f5204b664943abb208e4c38494189365efa49fc019251d242e2f7890a927b1794b95493b887a11b249cc557060524de1ba93e0926712ac1ff49318f025892084c109033524b606680f29253202c3c74925842609b4afc80949247090c53c492182aa622248ed37f0fe9246e4cc979092331cbc329491785da418a48ac37b24b904c60ba82ed028a04c2489c49307fd2446be294b4921b59ec82748fd883a23f2485c4b107fd242637f88a4920b107cc6e4903abc26344259818b283123fe11c96ba91fb12c42f983fe91ef1ed4b04417f82fe6332479c15b1e65198e0dd975883df0afc15c819323d5076621085eb0cc620a4ab081ef2ace07621d5c097075523b60a2960a91af235c44d48eb8f3a1f2409848e9883a129c8f480970f4e17cc0b491f729e5183e2f586630c1e1084ab048e7871622bc61d48e387ba3dba46ec4a7083e0ffa46cc60d17a5235e1258ae70f1d234e22a975525b9233e1ca8495297261b2464c6ff23e9231e0ad88c5819a23067ff87a4917f1f2445c45238a465b2428e48bda3aa0954b6e48bb86f65e1a45cc24d290522de72f94ef1c6522d600c94c89167054c91b48b18b26155243ec87d217122be1bd9992915b09a45ad48a3883a558488e83fe9003054c40096989117054cc0f488582a6051c71a487d82e205d4a778fd683b31c5430b401d803a07620f4c01d03d1079600e81e490c700749c7485f803a3e5242dc01d1bfd18e600e863890af00746744855803a5a72084c01d0211081e00e8206822300740884853803a52c2101c01d0405041600e81049053007489047f7803a535a3f9c01d27ed143e00e850e8fd70074c9447e7803a4ed2325c01d0c951f8e00e95728f8f00748ec47a9803a54aa3d3c01d2a051e9600e8e6e8ee70074a084771803a444a0ebc01d03ad1d4e00e888487ff00741ff4737803a4382395c01d219500ce00e80328e0f052c03b461d84723e4c30e46f385d60bb4a1480768dd308e4ad946e38f061f245e0462baf96549cbdc807683df0074331912103de18aa0c4c01d031202ec83746d7aa820e8a368d81b11351af699a90288d7705c4c2f43e58bca0934b16849b07ca5f2235ac371231e0992350c6ed05f51a7e43997088d335f2c03b460f803a17ac89086630842025cc94860f03de164c32bc617334249ca32ac6c5306918f61b495088c7750ec213462b847e53d21d5d1cb08b205a498383ab20ed189601b803b1d9918460aa92ce8c1f00742f584210132447c9c440d5823e03522f1c24d042e2ff22e4c01d019a644a2e1c5e5049a5f0496d45af867659422b3d915034e068c0cf89f48ac7026c25b94888ac31ac493443d1ad5657b483282c50b56452c1e8451982d253c404b84ad05430074066804b271604e47ff819b1bba040c08693d3054203b228bcc3f187611f461c44f388b24a6223bc063080e4d1c00190ee873f1184b55439d803a057c25680cd29023ffc837804b1cde139ca5b851107373774c58819a86cb59e49f842d385da01da146c01d06de64a44be420f803a082410780328423007494b8db90e6905661ca849525c103ee0cb842681f301b410840938a324a5a017c09904c100ae01b91bd261100964058776803b007401280fb005600740178b2913c100be00e85c313860e741cd80931372564c01740938b86007423e89c2805f122445e402b805e0564215802a805f00bc00e82e306d213ca018c2ab248d00be00e80f880570e741cd851713460d944df84772b2626da00ec02b02b210ac216809300620b4c2b3801d00560564216842b012600c416986ad0e2616ba00ec02b02b210ac216809305a61b0c36e839f0062158400e802f0e3a0a3419b80f48057593c3518563005610b40ac402b8126170c01545618ac2170e21581588ac3172436e85e30ac2170a2f1c0930b921b0c0ac842d00620e2439b45c9812617240ac842d05a517260498159085a593c01545c5854a0e1a2e1c6c10d4648722d7d5a306c90e2615283888b1f0bb4a5f454384aa10ce01f93c685a70b4c4f1843313b913ce1c68024873f0e7c1ce85428987023cb0042d985520b640fe43eda93e450cb8641598b5e010c1f6815909e6163c26180248b1f05642c7898e89e725b44c784f31341163e4cd872b131e0e6c24189892d821f8a279c74d01250fb60ac83ed0b1e170c1b491050862010c2798d7a8b87163c0ac898f1342024c3a2964f133516be0ac83ed0861056621785af02b2266c4cb89a10e86) (q (ReplayFast.packedGroup 6 0x26ba4a9c1530a5e254a45ec65d117904ee259813a92a705ec4a9999680c301847b94bfd97fa3c2a8bfcf192c3a3b8a8bac245070945c621b84e29f3f157cb998f9ea2b70df43928c42a2b300cc34381c89baf49dc7ae406181421e04876878910ee473c6eb8061214943e687c80a0a2a74f4c16480ee95932b249ea50f98f1243e43c05151849a2fd28a4d2930145451e206831aa28b44bc3fa476784960f841f488aa824f0e4c03183a5102a20343b681270ecd376638e97550e2d01866ec8061214d45062ec928ca10301048405137a3462032899c04721a144c617592eca2570e547cc507384aa10342f286e311561e3c8395121a25e09ba88fc15f0445447601d9402a2330004b505113879e2184b614611a7764ef430850fb844e174287cd1cf10ee43b40304dc5adde3712878cecd2fe63fda872c0cd2fc62532084c10920dd438e70e81771c3502be0ab80aea1c314cc86550d5895a059486a906ea1bb00fc0bd837b029e02843c39203242143567ff96b52e210426256809b00a2057c7ff8108a1a714ccba650cb881612840a290caa1a3089c60d50cb936a5cea840c55f2ee6527a83fc5db07d9088e9858fff0446066a412c403104941de15982b100f61f1a7eacfd510ca0024bb15073800251ea82ec44b26be4c0a20cc4192f0520b61c9882d25ed3ebe24a840b1f5d3f8e1c9882d332d3ebe0bd92fd25dd3e6641691d49f2f120463a4f95804203d2494c929332d002e24a85e10fbe002cc1e4f9393aa571c07a4f9182aa576c3084f6196ca099c5c64ef78a6631ea737c17b2e01380608d8fe29bff125429586ff098937ee08d85330919379e24a892a81ef045407b4ddf8aae5cca5dac5cd176a175a6edc22b0ba936e601b95ae9b575a048f64da98f2a02ca3ccd62f2bc9194632883710f31368620588929b3f0aec0e44451a46a11426c9c5510fed36160ba973a993b116c229885a90c30f3c2cc8419193a1b2a030c65d0bb609542068c290ede51ec81a91d5290e588c31781fb2ba601841b08860904f017c0a9837b104e40ca6c0c65d0bc535ee67490fe9af3084cbb44ce990ca44b4b0e4cb3a90e20b63cb882c995b21b4bc84c838d8a1b042e649cd939a45fc62a4c579bfa3782629c65f18630e0c613c24d0dc648021cec16327be0e7260bd80922ce565a280c4a102ee14043d54c11807e56ba605d9770e621b9c1ff493d8e4a24f2604c38b115e3142601ce6d029202943c4876d2f9518c6126863097ff0934bdd8c028b87197c20485c297fb587476f4bfb90aa38c2318c5e50c6258725f7d2932ad518c6af7863097c35614564d62f2a850e161c28ac897a72ee43a38b8c97a317b42d147d9b2761f645e8875f0e9a33025e8c7d9327631943a28c60979f18341ff4bc9987a321c3a38c8a978f321c645873b19112f0661e875919112ece4e191491757026c1ff49198842096c48c4a8dadde5faa53ad7a31519262e1f7998e8c1f0fe44c541d98c1e07624a6d90b12990b6616e82d892b32564b7549e58eaa29d24e6c75713c9258e36189cc920715ec4b148b1883e240a30ed90f0c39158636385608fcb15ac458428d8fca0a322e4c09b0b912d9e2b58b669633014458c4ba58086563a5b8c65f23bd18ce32f863295871b2456148538136214a5b1c3f133512d4e15e8b5288e311c43674b538572097432a4b4ba742442411281ec951319cc340871a81af035c5448b3798fa30ec3a380d6963f5f8ca224b1b927e3252573cc8118fe1cec63e491f8552259a480c9271202099c48f465383ce194a564cc27141d2b1655d8f6b201205d47e04abb82ae3cec0bb8f2894d332b45348cae901312bc404429185be0a42531c75514c52ae65a5873f0ea22d4a559cab31327264c55f875f1541264e3b0899295672ae455b875d153d2a3e6588caf0e823142544c7452be5006600c973e94bf297c53d826d14e129a639d8cb086032dec5b883011715298e3ad876118cd29865308aa114d2099c5444a6194c209ac1348a6294c329841368a82951b487cb20914895173e445458cb30eba3152545c7570eaa1d3c6294a758ec21d2463549e58e7a1d5462b49e394ea2a2c5478305151927865fc95f717f527765a58ab31691276e1ba8210938f16044e349d7957667045648ac48b0316048728cb30e82314a4e9c6c72dc9271e4e388a4861f03349c6813c8613274c18783091841274e6048305181527465e78bf906122f1a329d27f04ba194a4e7c0512eba07c401681c301da5d3ca00437186ea0dc432949cd8d5a45624e5d38d0271272635696e88fb364ec8a38cad0e8e31420f9d1370fb245140f9874f18d1271e5b88bb3061e2e2a4e2c0cd00a256dc07a43aba69e0eaa36bc44b0dad02c63c680b093871bb417b49bfa43e590417b407980f2259a4dec04b2c2526ee15d846f2f4126e61ba95088bd306f412590f08bcf17a42f3866c936f5304972903286ff002481940fd8df603f41bf817131aa0c5a260c1750982029c56a48678f0e449c9018781105605440bd840b10ce4d9a4dac7ad0f561e7487691cc936301144b449af808a15444b44925924a09ba4d5c17b245d26a61c58ace93470deca1b4867a87a219a4d0c23f0c3d26760de96b6889b0bb40a683e72fee1fea222c44d08890a4611c8290933712b4414499780ae59fa116d26701e1) (ReplayFast.packedGroup 6 0xd54334944f105a57b42c6863312523c6c32f831a8c673ba43198ee2905b0d541ef8669289e28cc12a840d105a3c1c786817b070658a2519c65f252520b612a862121ee1e3c3c887c9103a4c0c8bf435586aa095420695ed257a16344168a331e3e197c8a34633b32e51743194a338bb61974317887310f226643ed970d2d5a3c0a416c255081a3b9477485db0cba18bc43c87db2d590d5612a83df0c4249541aa84a7082214fc4168a331e3e2f761c1853d1876496c5f34a3384aa28cc77c8f0d329a5142416cedf25123b921aac82d06aa3c249478f1686ab28cc7838ef90abe0d52519c65d0bb6095487b8a330f1e0e0c4cc970d1e0520b676f928f1dc51a661f98f0686ab519cccb4157895a447a08cc53f13bd02fe02c92f7023600e410b93a4810302bc0ab8f3f017e401c5f080c51c9a4bdc3c787c90c0a3fec04093df02b61a62040c03b00b24bdc3c891bb010204645ee821504321e5443b91cf0f1e203c12a8d951b3240742ed865d105a0e9481a827525aa111c22786d906aa15648814be19fda35445f040bf87b24f9c94d901d1fda02fc5f0c0c51c991c9e7458e5d1d0239dc9ae8e8c82af3b44057c621015e055c06283d3009605a492a990711b21c9c70e8f471e763d0ca598f372c423ce41c5826106fa2b261268bd491b30f4c2078dfd012e19a446c950717f655da393c40f018a095492a8169012e1c9cb109141046601dc42b8ac917c24bdc3ca8877239e1e3c4cc82550cba20b4bc0903504ea12843a0902690af14fc94c885713bd1c9e0628255009605a4c8394f1012e1c9c28c8077159241fc5f0d023205656a45f0507f84aa176c32e80bf20fd2b2672a8ac91c9d1c9e92a91d907a6103c6fe853f289e105c94c8c9d13be196422192970a96153c42b92c507920cecb078021042603b439385d2a3b3392480580bf1fd14506807865f04aa392480792f7113e589a83fce451fde3fd402c9836946b197483f4157815e055c79e80c51c3a017c8a08f3d018a38748ec84110a7e28d48e58f3aa3b30f7c1ec8e1d1e76017c2158423146a45067a096891036208428c87c90efe40cc79b962123b128d601d8d531aaa129c0b4994b2532277c95a8f4282af45040628621146a495428c819504aa49cc809815704c22b7a939d28f23aa393c804878f0f2200ec9394a35a89e010c29f8411018a495451a5141884610ac1ec80c5012e012ca78816920ee28d428c807722824a3c2508e4b200a20b46a8901504763faa8a0ce4f2012354493b8fef27be408a51ac169094e47a4ca58a351c96401493b9014946b129c0318a3523aa4a243ba878f1ca240cc3e48ff12c424502962ce4520fe3942057cea1258a4b3c76a8669015e103c76c865f25c102be334944f1da610347678063260620843cb949b2dbe02ba967cea1259e3b6432d92d3018d4b8676c8621289e265476992db98165e92969c5db081a57b42c6825512af18bc43988790f921e5c4ab947aa59f3b3c75092551d9a0e4c9478f991da6124c208853f25114b161ef80c6a4e7203c8dd881d24e54af61ec906507a257b429f85a528614ad622186f125494ab61be865f04e94a9632e979307494a5e6fe83c7078a007c2ca8c9c921f243c28f52939e363c34947d81b23a94a2632e85db04aa4a1603191d52be21e44391881d2b0e147293bc03b25ee1e3c4079345105949cebff83a4959314c45644417882e129c1ff490f921e1472935c227336149a62f2824d2379499ebbd8f5c9a675bbc69951e382e2622a8b9c23b137a478a3dbc7b722e52b36c8b8acca4b732ec15496a8a4af0e2c5ef5141812e129c42983ff2ece4502872c09b21c948962569224935f054c22589aea48f112c24649c582ba2712921d26d246f53543e9522582c6139a222c4451151252e0b5894aa4470dec921961ea43b05d4bfd521180a6037c1d74fd584963f5487e47bf8aae1efa900c5e1266d0dfe9008b6083a30dfc0e8484fa1fa5e4434b88b92e1206fc42795d0a40b12cc1ff5201a8722e2a8fad5912209478e03b97cb26363fda48bc9171f89477e9368e6aa3b31a6479c4bef86f62fba8e6c143020147260e792b50fba59a28e0d323036103de10b903301ee021a8c9c60d171923ae8c99434846712b40af88c4825b0bb40ba88eb0f1e53840048007025a08ca442c8851cd639340a28e3a910b46bc4428e46a37f052408048d982d22364a784b8397061eb22bac5e10ae946f60de936d2ad546e60ba940a9f2f05d4a0394569533321c7cb8a2893a75a242328a988c5328b450a862914511b2e9b78dfd301913a627498e913a64afa2bac14709361b2a228d3490aea11742289318a35f054c0a68076a2c719cc8b148c793aa11bc25a8138883b12cc20e88c6a35b1e0c3ce975b29d1438e0ab90e28ddb1bac37651ab94da18344f14bb385ee1bac5d9519f81de640c44348c189662302484c6f712112c6608a8b188f470e548cf46cb8f4623221e7c3cf227a15b4b6180970d96218447e8560a34b12cc46351a39eda4f7c7a5519f8bc220923d1c2ed0f45463ebbc8ff68ddb1bb41ff421d853208e4b6a815d138a0874b49938d05e21c441a4518da8a246dca4349c5853227128c4cb5b014e2a0a8c1c65d32a6095443787db24d926be37f855f293e26bc40a83e92e3526beaa0949e87af105c1eb95eb00de))) (q (q (ReplayFast.packedGroup 6 0x1e3c3e4879d2a96095405583df289e425c2f2822f02120034bee8fc283f702ac12b80b083830704848903f12ba502a0e0c0ab01621dbc20682550cba451c42781fb0b1a084c6148557038218841ef85d307324e841308b56a28f21cc43c88770f061f6ca9b94d90145450640290731dfe0ecc78141c19c1a396401e81c0900b4a6c05588050162014c1ec8bc324aa0ebc2ab8c291bd2413c6f5937d312e35464698b7c900b4a6c88b82c508aa419412a8621015620146a88261048645048398ec323723b928a0c15d2eaa531c53592dd02a2350a89bc175098e518ca434a5d857e0ae452e4d51900a095431080ab048e18dc1bd826107162d6a402d0650aae103432e8fd48f2f10449024417a26e105c055911f013a662c04044179aa244dc40292f70f1e1f243cb8ecd22e644dc40284169aa344dc40292f70f1e26643cb8ecd0156020403e900b23b2654c3028ff6900b447c027968325364bdc3ca8877239e1e3c4cc80ab0f2e44dc04080591aa23fc4ca987df1009270e0ad80cd0272270cb825137a5ee1e3c3c887c9237664c49f6511f80fa445e05580c6a22b02ac25d80be8483013c0ad88d304822c423cbc40d0f2d198e1c19102821304243319428a207046c29c999a8cd702740a88bb684af103412b866b2c7d43e69c69576a1a361c44a895c4a0ff396ca478e5e80f7026c03d8968a0d312cc91096769f2f051c7cb502fa05628a42158a38a057196421698069f3363347cc883f000a4d327ccd8cd31b6210a75ac14702ea4c3c2634d99ab564cea42bd98b1d25201612a85db0cba40d4300962304ea545c402963a909f176cafa46558cba213a07bc03901ed194632a86508c3b104442b421d8c3a0872412c39510490a860ad82a09b2b100ca5649a78292269a671c53519c5158e341856293170fe44c54b2b8cee2caa1ced31b073933c620994ba99db12d4ad34b1f8f8e2c7a07ec15301f9056620181588543026c1504b6796ce443a671c65f2f09158e33c85628c77107c31d4cdf881a3ad25fdd13726412fa63d48716965719bc33a86712efd01ee082807a931b45dc39886e709c5225e839898d01623b2444b8ecd1da612541c9840d2f852636839898d01623b247668b2b1c0e530440a876d264d2cae764898d1d9a02c41c9840d0bca5f0c46b849b1d9e0f5c03b498da0e6225e05896851d923b6476a85db0cb61bdc59593268f8b4604887479784aa1f1236cc431131a31fc3d4917d0e2e1ab41d64633881a1e5a20bcd511fd10d562ec8416838333b467890f91cf5058e378982682630dec13740bf810202c492a80bf02c612b4a78851927163ffc29f89df06563bca05fc0c5026202fc062813103824c6ca0581751c6e5c3c71f41c1a9e2012c0b4990723723354a05817b1c7a129c208853f32960902098c1310236095431992f706aa40bc3ca931b239e40fcb5690428263338c72c8cdf1c660e4c12a8175290e1e3c3ca89990f92473c43b813105fe4c6c730865d29065ab481a978121fe32cc0e086d90d2e225a098ce3302ea521c3c787c90f3a04c472b43558c660d547d04be7881a179412b81bd32be02ca566c2ff02ea051456692a123112eae1bd94d50fa648aa1aac37b02ea05141aa49578a3210441194355a4de521a058c0810c420d54755840d1756255c12b929b1df602c470882610af619a411383df0bae3c549d083830cbe4aac92b40b180b202c4aaa495797560d5475580811e22095494d8efb0c6638444ab8f0f332e1e543c88877103a41ec981858d2bda3c124abd29b1df6197412a85db081a2f9c78295ed0b1a255a5f3c4110726197412a85db00c647547cc95f10f22124c391881d2afe118478a92cb0a4d18ce206863297570d54755808117563aac12a8ee10c4219a46a88e1107be3c541c1865f17d2496c61e4bdd87ba031a5d5cf1104aa3c5491b96ac8c6701643194aad955a3c3a3cbc257222a4c9a1aac08106aa1e5c0634b1d9dd60bb475d4949813612b408498e32851251678693331e3523c60828122905b07cc5b988a48f2f0f7c3cb882d25361e5c7538393008e188475785db11e2103cb5595ed21a216542308eb30a7a251475690cf08124eb434184a91d3e17d45d549458f2e23c4759853d070657b42ca96ab1a323454310853f08ce0984126894917b62d8420b838b066636ea478d29b0f2e3a9c75785db07260f7c754840511e23ab42998465275a3a7c86a906f1d4a091493c837b170923c63cb83df0c4214fc759853d04c209345f3479787be1e5c2bd8669044e25541c5862104c219a412a88bd97d22c741368bd48f2f22f4af68595008e4344b55840f07be188412a8797219e1a0c25482610bea0ffc04d92eb11e11e5e2ca858d081e14fca2789450cb209542068621082e176431788790f2e521c0b898c923f122f61ef825525362f7445e8f091df23c1c32e99971fc61e5425091cf1d7a49b486a8eec917b0954310928f1e2e22f473690d5032a3b04130906897bb251412a8621094e104429f944f07fe19642ec928517ba3c32478c8f1125305ec49449458c4200bc12a894497c31bc4c2c435586aa031a519c3d92cf924a60ba8ec08c67445caaa412d828a04b21aac08107be0d54319882d8cd2513c75686211d660e0c32f8725187a5eac645463386aa3abc751970f24aa3a9a1aac3df081a) (ReplayFast.packedGroup 6 0x105c20690731daa381c2ed865d03823b341c9844b02120a640fd80770936528c9948557037651fa0fdc0610156105c8398ed51c0e07ec44b41099daa09141c8810916bd07ee32e8d2304aa10347ea94d50aae21943e999532f2209d41138ecb0de20ddc0ae8299068a0bc44e741c180c23b5432e84171c0e10340e09064821344e45988b6880c3018420b82352636126408481fb094605d4a43878f0f920314be58e6a8947031471d41fb813a02ac0fd4109846a0314084844b0a7244dc12a86210156098425d849900c208d498d84171c6a22141bd838b23111266030823502120e841cfc0ab073b26f41ce931b018a0c6c2088804863703340ad804b0542454cac896b5138508d608480ab0932018408484170a72112c89b831b12ba08d4702839f1d6e0ea614c92aa873f14e4084844b226e179420b8e0504aa103446b961d1d7a1f24af688730b1a128c763423580c2257418d8109097609541d083930156026c066815d298e445c649839f075212cc56b879718ba3ffc4e282eb0bb205c4a43878f0f922f9c11a8d2703762d5a1cfc109072617941cf43a9881a34fc10e8ee32f866184a05439f881a4c4cccb431b8a72042422591370976095431080ab06364a8c0b7839f1d720dec130838b15050e7ec108108863714e412a86210156098418d839f085e22bc1c58bda873f22944578632863701844ae86210156098488b831b0752104425988c504aa14e41bd84a501361e5c3068411121618d4215839e8c6b41a45ed950d031a4acc4e8462f808a0f54037872b012a0e2c06f8bd6863714e418d43a9a22e0954736837b0751150e1c9949887531884055826107be0e7e1c58bd486374a3c4a9831b073e3bb2120c42f13ad02fe21781f280c3105c055825500c20ea404e8241097602fcb10863706f6588431080ab04c203142a1455b8a2214622a1c6370156255c5668e3e84830ea403084170482150c06283a88a8714e4084844b226e0ea403084171c7e150c0b0863712a608bc42b45438752018420b85390212112c89b8e3f02b60e4c2068e6128161aecbe144a38cbe18ba1d4c10901560ea425d84988753042405583a90933608405843a980c2042429c844b226e0ea4c108ec287530ea4251806102120e8405580cd093218dc14c89c502ba5b54baa9711192612cc25a956f298e61bcb49868d023e1ab416082f12cde46541a244998a72095431080ab05fe098412284a4875314e4084844b226e128c0308255081a150c3828ec31b0e36247d48bfb30f6551c0a883a91f9a1e24aa986970ab657b443b83e90932125c401858d113a18d4317873d0e051c1631080ab04c2188408483a104aa14e422580610a8618dcbaa815d01360e4c206824316c229ac5af842502a25a4c77285f512265f0a2a1c53904aa188405582ff048e0984252cb6108562d72251c0610212105cc108e1480c3042403080ab0a8612ec20b809d017e588406284bb0cba176c1c9840d0156255c5d58e3519ce33ac0ba94d51faa4d4465988650aba15641c184a3094a1c122a1c54300c2042420b80c50cba09543b7918d290e39743ca8605239e477a3b7c17102ea05ec71d94ef1d15150e03081090bb60e8420b840d0a72112c75a8c2d146a460c31080c50a86181471a822f1cd9150e02580971c66397c45b8e5702b60334baa84110966467c5ef83fe80c3042432e85db04aa10340558061097602c401f956b18521dbc5f791e10a86451c3c4855d109e40d48e795d30da65ab444c4c6d98da10ac2178c6e98db325c2168c6c80c3042432e8255081a1884055911719be02c401f8543228e0184b5e884e99bf04242ed840d0a72112c75a8cdf30423f8e1d98ec699bf04246168539222e01141d08ffd02ba3f8c4e28299092612cc7c98cdf22565aac3c095471e0d3f8e32e82550c4202ac13082431fc53ff629c865d04aa18840558261048a3f8e5b2842f16c130b624a8fe28a2305a4b1084a729de033442994810a2248925efd6930be92d5e96c89b092bb5054084492587be541a460d4cb0fe9201698d91a48ad3033446041098ad20274084841701565a2c40280c503f639da402c1090ad25a2c98d8255082e14e44028411018a399c1bd88fb234a38da402d31b018a399c4a98e788f3339b44c390868ad302ac2b49073016115a608484172d0a15a431080ab04c20954334857b20e6383411388ff1dd60dec78186338716197c5ef4569a22e0424b428539015615a48398edd26ca18ca2b4c2552d561184839831b1dfa0f5c7818ebb070623ea18dc40d02f61e64ccb425782a20dec8a496250f121e1c8e79203124907ee7fe80be8213105c08481fb04ae031473d425783f6042420b8257018a181432e82552486399a12bc25703f6042404e8417222a031473b425783f6042420b918304ae18140628e6684af031432e840d1cb2502c6168633063605ec73a80570b1a15a41e983c883f74a6c0fd422f8822214a0fdc109013a105c88a81fb045e09060628e8c845f0424062810903f6027488a804b082e33ec72e8cf907b22f0cb618bab1cd6234c8dc8e3a83f7031420b853903f639846818d01009602ac1ec8bc32d860904a0581751c7d07ee32e8255081a188405582611faa155c89e842b085a2fd20e0c5571fa9042620b80ab100a450405881c103f6424473d895d290e)) (q (ReplayFast.packedGroup 6 0xea4a9282f10b1605d423b91ad216616863d689828b174dec7e642f192560f84449420783360b14221806b0b4254941038ec31e1205d40a3849b080e26d44c18f1e840f14e47f181750f2a131c786947d1075066e03595250336081c0a8924b05e2422423b88ce85e30544925815101461e243b6878105e22e747de420780d6066c0a880450a7202ac066815d298e324c1ef8667040e12cc62e8fff02e2061c5a992b92ab60454206420780d654940cd815d0156531c33383df02a212ec5a9892f0486028c53d8867040e421c5ce9096840f61eca2196530bfa42aa0cdd52500d602ac0cd820703be3f8c76142079d763bfc77c93650936101c99a419b808a01ac25d84130156026c066815d298e324c1ef8667033612cc62e89c51ffe061c5a992b9040e0b04328859b2e4617c42c5419b8cce0f7c0ae80ab298e549403584bb082623e42258b53125e066a005d49f001620320cdc3df02ba531c066804504862e54b49819b22a64e3404786a70d62175a0cdc0cd02ba324ca63809b008a61947ff83ff03364b646cf83fc925f089c97c89c52daa4e34353857f0bad23e677e99ab1df1233ea0a8fc28f2b051c93e870d907a260a035c0ab00d6031a2d7ce8b291e3a02035c06b241e1684a9285af1e2242945be937a8b5f549403585a1241e16bc20b85290e1a2e747e4470d82ea050caa4991f0f0e42a490192068b5f483c75f817513863c522d0c0ab07530574a6382c507524192035c0ab00d6031a1ddd69b065d04a67ed911d1c7d01ae03581291e224244a9293c9214904a605585892a4a04a41dd9089323e3f0a1ddc0ab0b1200fc4a981c7234e43bc85541c79fb6523c7e641299e12523c4a98f1680d701ac0e395250252168403581c72a4a04a42d78175077516be9e48fc8877755ac3c090ed0f121db4a4d82f11f9104a677d8ebf1e0a05d4203806332921e3c3c887930f92203c40e920307764cd4998948502520014a1e83a48b433efcc8f908486bb1db4178c35d2909071e03580ab019a0574a638c9305e212cc62e89c51ffe061c1ef866716a64b6416092b91362166cb9181c70b17162c2e842f182ba033464980ab298e011420985a1155a199c2d7966f30ca0bc41fc956322a64b6408f89b122460b022d7c1711b42423c85194cb2ad5168602295ed2d561b142d091f308de0b0425a8ffe80d701ac28fc529082d01aea9280ab0b1205ac2098795094e14fc197811903de114c38689d70e5e16bc28f806b2d82466459185668b5f104c2c485ae80d7114c25380450a3e23e403587c723ed16be386816b008a46a40c982b30196047c8fb80ed125e0a642d74795aa4a02ac2c48195119e0f7c3338b0502ea050c57d86610f292c16055819517f6248c3308afb02f630a456249239fa2523c7ef48db885610b458248cfaa4a02ac2c4816b11b6233c29f8922919f02ac4674c2d88da62dcc5148dbaa4a05ac2098be3185a129c29f811913ae29e446d8db50e5e192c31c8a9f150e09ac55b4c2daa4a02ac2c4816b119f06541ef88cf02ea2952467c0ab032a2fec4678a5502f630a69e48fca97f73b04a478ebc919f02ac562918b1f7918d608c8467289e010cb0d4589882612b4c8587a5119e18d20bfd1ff0dfe05fc2c44bef8faa09ca1fbc15b019a0cb418f80ed07ee5c125f3c21727c601fa5efc6ff30f52eae53892a114992da64a0883d1b09044e0898c492bb92d8607a99032ca1270e1c189c293ff27fc57781a914b10bce04b94290a3258cc20e84b305e647da5afc21700fd2d5e04d999e9663219cb124b2ba1520fcc8294a83a30e595c09f4a379cea399c1f996211cb1275e29f84a7247a58324e8c17b08ca2b4a4e7d2032b7d270e330935091af3a1446b8e6092bb0decb9649538a7e105a489c8af11d30e2c5c248cf8a7e47a245bc53f11d1227601d81753131226629f809b02be41bca14879732d618740c382f323320dca44bd48f1e15215e01d9898907305ac5f1961b0231200e1e983c3146d1e96209809b095a057c066906f28523ffc3d2819b05e65ad415f91f701e20c9cb8f47959e363c343ca8ec68787104c1e983c28fa3435411946358a7e104c04d86348f2b1284a48476f97c6586a382c11b0f611c0e3338b5309311aeea03949a8933014c1ec84988d2f101c7cb463591fa18ce256809b23ee65aa2b1ce7b1a02340c251c3d900a623f424ccbc329a20eba247c143006e6202228c0612cea390220bc3df247d10368b480a28753199c5a988d28723101c066806102a25894467918b0f121e1c84c81710ffe480c259986520c6095607e90a0846b05441d7844328ee633445241fb9656104c1e694330ac637f422a8450838305d48d687ad24390426894962480c30184055810920e60202084c109018a04240e0931b00c2105c20680ab1c8e5a141ce83e500ed070608480c50212018420b8e510cba070472494d50896219496299530c0a391a0e0ce510cba012c2068fd50aae2f0a084c4bb00c2105c20686210156225c130810920e6381cc9e8ecd0896070403b83e507523b2a0e0c061082e381c055889704aa033404d993d00a21884334857b044e0f7c2e8820f0382168cb498be483830f7c2bd82270cd2175c364806f2d5632d489989b108c214a408a81bb091e442c3e8883882131884055826100c2225c02882550976) (ReplayFast.packedGroup 6 0x6da059d11f00d701ac0598129018a066c1838e93016a397a183c0b30252066c062800b24aa16bccd58e691cde3a120cdc861286504a605580c7001601ac059920f20ca54940948e6d03363c5c85590b7029e162a0cdce6d0aae066c29c815314ae1a64771419ba09a0fcc8514129801602cca9282c51f76483c0358247025218dc183837b03364292094c00b00d6091c0599525058a3eec907844302520dec0cd8e6f0816224c782419b815627442329279171104a60bd81293356519477641299dde419c4609030816701ac00580ab016603140cd8e6d1d2639e472f89af1d1614640948e3d1d0665248d09124833701ac05980c5001602ac299817b0336398431b8e7b0082432c71f85191d1a054ca3c419b82f614cc03580b3018a002c055819b08ee39bc86587270a3238e471b935d1c65066e03580b3018a012c00584130252066c73783e88337399c7358e570896527c40683d3291504a60b48802816701ac88b800b048e04a431b952501663c5c4c390aa8167002c0558307016607ec0ca86508253002c12395250d2e04a4736837b0ee2053c05187890f0e1ffc90187990a721bfc0cd8f912bce0c5c249817131dd1e66826908f0abe4faa3b8cee31dfa26bc78741298a6605ec3b88b310252523c8334771955a39bc0e346978016091c05581fb032a1944736837b0d2e053c05187872406199c20b838b0a522e346c286611fbd1a5e49483df15a119460bd88af135107ee2098232838f523c7764129829e028c8b389a280d7002c03586370252071c0628e931a0214cc0bd90cb291e38fc0fd8e84838f04a4035800b0156031c31b920f2a4a1944852948f216d04a6005806b0c6e014405581c7018a3a4c73d831b0a6605ec8658128838f002c0358637038e3a4c73d90dd1c290c1ecd58b311e1102ce0598636838f0c1c0058637048a071c059865182a6162c7848b312155162ecd5937b1e2d071e20980ab0fa202ac0ca800b0c6e0dec48981c702ea2b3c048842b006227e456a847308fe2b4a183c00b07aa0914183412d82f6522c3d595e6816742dc78890dd212101ae94d8051001602ac03580c50636178412580b327ea0fa42948faf1cda15d471e40b3816639b47418e3d080e04b2059c17b081602cc3c7879d08ee5e7ca478e3888ef523c73443e981560c6c40193f502d214a47458e6b0f3638ea1d9c17521c10c6e4ab815b06362c42035c06b222d0d46b1288671cd90c1e0058912840f523c736406b8016092c0358faf1cda1bfca92820730f61e62103c53911f2112c7cc419b86f6054c1c58a7080d7002c122824b082602ac03581410336081c11982af05620d440ca888e833754940cd42078016091412580ab0f4a549433384170a5222bc1c595e9171a1984491406b8016091412580ab00d60a1414082b3055e0ac41a89947111d01aea92806b03372ab45ce88930816428a035c66707be5494005824501561e940ca88af07162c140ba8ace801702ac03580970096059c06299070016066c47e87028337002c035816700960314c838605079e066c183811b040e0ff482499ab20a90c1e74988d71d0a05ec1f48e732c5e226a0cdc19b0236081c02c860507661f7c1fe9056840f046c1fe804b02ce02a4302820724aa41348228fa50a6605ecc884207815665c4150904d208a124c299945883371814062907f016b178412583f3267e3a0c3b6817b081636a2005c06b0c0a081c005819b016a01ac103800b0336059c02580a9018a181473d830703be38fa183c0cd15ae31743b88325030e467c2ec85f101da1aa446b934120d5066e29c86050336046cc39830707fa1ec47d043fd80b22f9a183c167019a2b5c62e82eb02e253120cdc0c50c0a066c1838e591c6e06f42f0824b02ea051c24d9485294e1f343c7879f015a001cae44307889642040ef8e328337059c02580a9018a18140668ad718ba1dc4175832502e217c4076914f03920ff402b94c28017081c03586050016162c05ac059023661cc5f3903e8017081c29c84bb00d6059c06286050016046cc39819b100611dc3288697210d002e10384bb00d60314302819b001639e471b81470169002e22581df1c7a002c719419b82ce012c05480c50c0a02ac066819a840f01ac0b3804b018a641c3028207116e0c1c4868e8c860f01ac0258167018a641c10388b70c0a02ac49789b513863efc183903b02ea5d1c63b49c3984652cc3ba8fa521da48a24dace5d1cee484c3308e90925f059c02580a9018a181405580cd0b122b5c62e877105d60c940b885d924ca110ca628e5d1cee157c0209213293e5cbc40a420780d6031430280ab040e0bc42c4858b00b2046c4678175049631dc3c891bb18462d7c81f48cf82523f0a2c5c06b02ce0314749948f10063a12178ce8d2122447485b420780d6059c062860505fe081c40182f108ee05d42c58651210e0fcc81e465182ea046c02c853320fa1284ae58791207246ec5af458b8236447401d94b3238a101c823447788ee3e847e094af1f7911de88e94b31f4d0bc639382f1146e0e4c2f0824b07525d2472f43a988161284cd9950485e338cc1f98e38840f01ac0b3804b0152031430280ab019a16240cdc2a1096a454cac8914f09865ad4b37832524ca5a4c22f81c90d6241ac03d406b8156031c03580ab03360b14221820702a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d5404d80d5001602ac8a7822315ae1e5c19285f52ada4994b49854b1fa601ea111c08b02ba1814062914f09865644055804b01520fdc005826101aa018417b96b5035215041258ae1033e2f6a0d4ca61085e2a7c543826714cd022e05580c701165c44055815d019a0354005804501da0984121822315ae0c74184824b140606a45ad4309815609841844223801602ac130806105ee092c252408b8156031cbaa809b0016088c832808b31961e5a045c223058a419402280ab02ba531cbaa80cd01360354005806106d6022c2a693191a8e05446f7436b87a20b14832804501560574a639755019a026c030808b0a9a4c646a3937b1bc1088ebaa809b01aa002c111969306d617d43cb436b888601848a596ab0ca20dac34c86bba8ca1a5ea2190ac86d742e4849836b214d088e04d800b04462b5c04589b12ada1e5a111d6d502ba0354005806101560bdc1118493096a433cb5586510d2e1a640a8844b2aa51a6603090993356422a34bc061217242f484990a726ba414231acaaf153a2994217826d156116be0b885af0d760e0c31a8bf104ce2d1231ac50d2d5642d217ac9f513e210bc17a45af965e2f5c6228269085e311a17bc5330a7242e217ac9f705ea09b436d89e885eb27b413589f681ab002c05580d52c4205b406294f104c20bd429f8119066a07d41c1853d04962f6a17ac0ab01aa0bd4005826129e20314b108061032a04d40fa853d05ee0cd459197ab065a435cabe824b15c22b8c572842b16521cec5f541f580c207d408d8e9c85ef02ac130838304962b7217ad4f102da58cca14851908b60bd408c41f5a0b60ff474e40d580160184055816b03ea18d40ca813505ee2c8c063920f01aa5aac32885af06ba14f433088db14aa050c7ee948f1f9d194603088971e310356022846f1f260354c51463582d61044253832f023207bc22986510c6a031a328c4a70a7e104448789d72766466231ac4a70a7e104408c890f2bda0f542ca863485ef07d40b5800b00c202ac09a82f707063c84063920f06b916be7f0909d234e430a2c7c115035e27fa1aecfe5218e469c85042f7832a294c063920f0b5e0d742c7814303562bbc21782f71fc916be78e81431fc1163e1ae81431fba3f14299956b0b17459c0db435d9e3214cc577842f1e420bde3308af083eb05ac055942920de07d4191917b023237720fad7550136002c05581f50f2e22642fa854f2bda031a0fac00b015609840b584ad1ffe41bc86a8c252d6a3774121810f30aa07d417b81a90613092c53542f7971212045c741f5815609841258a02826b05d40bd8fdc8227112c840406baa921e241ae87808017002c1c58135023601f4035800b015622bc0898097083a0c1c47e871d03ea0bdc2c5853d18aa286c18486370dee3ecc0ba8aef2352221a2c5c8af023601f445283090a7237c46f9849885ef07d4005813500d6044c20e8307012e23f438e88af0236162c17b853d11cd0bde03e82f68b1707d4005813500d601f4089841d060e025c47e871d115e046c216858f0a7a3024184858a8b1f002c09a806b00fa044c20e8307012e23f40fa871d115e046c45293f5061214e47ec9095113a42a2184cc551436564493d8c2106120c2c06e8a9e87d3025c47e804b25361c0c1529077053a16646ed41f5801604d4035807d02261074183809711fa10ac38e88af02360fa492881f50b17198431b43e9801604d4035807d02261074183809711fa10ac38e88af02360bde45281f598822864ac8927b183e0c2c94581f4826b01ac00584130156044c04b841d07160bdc96888af0e3a031444282f1026a2a7c05383d9227a5b0ca1892110b7203ac5128753138d04d620992d1012e1c7447e804b085610bcb61845d08aa04d423881f30d86143c1f49077246911c692f82a50e0504d638e813523dd0bde08980c500d6002c20e88af060e221417882f7153e029c5c542f78e3a22bc215847124a20bdc62044719cfe3a440ef8e4287d3143c285864307890c1e04b81690c390bde33086370df63a3209ace9b12123a42089c06b001602ac08980c7241e22bc1c5813511fa0b14122858b0e062e3c152925e826b026cb33816f1195044e05580b50156031c005838b07d201ac00580ab115e163c123858b171e0c1cb1a892711fa1c745c88413096623143338b8d0b5e18dc5b9813505ee487c08982a708e2149a2d7c9090cc22caa2c7c58f02de4a8c916458f819a12cc122858b171e4e8433382272bbe2e345868a831159162e5c280910856281c2448b8a87d3254c035430782de4a8c53842f18a7a14e474840b5aa4a031a059c42f154101ae03580b3016a046c1ec82f1014e484450442f18166002c02599bf253602d2094c4b70cce2f0cab192dc816b002c05a8e6d016601ac03e80ab02520bc41f4830700960c6a1f4c06b016a04a4178800b1cda02cc05583e906f6046c03e880327ea050429481b90f5e46ec6118fc10aea423a1f4c04b00fa0c6a178c07d212e61cc1784129801602d473680b300d602ac28c8129060e0fa223bc14514a649244f343e9823601f484b90ab113a233a183c3e918460c1c3ba817521da3f2c203889487d33f042c79086860f046c611803b0eee1dec8e2880f2406101c1d2976f1f9504a6059816900d601f440140b580d6046c005853302f641f43c99203115e) (q (ReplayFast.packedGroup 6 0x7a400e8946831b12b4048809b00160184055817f07e203340af942920de01147ff840f08223094b5a82bb021a03b40f4818d040e41b20c6c32530e105fe256800b013602ac1ff85ed02be50a4837823306ca4fe4a6398a908a6254421f9157057e5aac4eb8c2481ab17ac04d841307fe12dc3f98665019a056c4df80d4825b0e7c00540fd87aa04b2048c00b0bd6026c20983ff096e1fcc33280ab019a024498d839d0096056c4df858701ab5c141b8839a8123445c00585eb0136104c1ff84ad0fe601ae2a0841680170184005806b012207040eb82f506f6063406a80fd0a7205fc25f8fe082ff054c29c806116d23904c39960902fe3f1207ec4ed06f601847478fd7217a21f408d8145170606c206ac37b00c2035417b81df03ea2da407e8fdc85eb018483a8fb90a7203143828e7083af0244035815b03ae10442b441d78122012c0ad80a9031a075c1bd81c10016018405582f703ea0a8424982f51d3203f486142f580c239bc4648e9511ee21120bfc17f0f5907d60308e8f01fa42e20ebc1c1012201ac005806120ea18dc7d78e6d082246920e0c09100d6002c030818d0382075c20881f506f605a49689299088608d49b480ab04c23f146388acc846b02ac130837b1c82092c56641f5882201847388fb902ea4b44831824b18461e3463b41d783820634048806b001601840558195026a075c1bd816903be046c07e84771fb9077e0308e4107663a520ebc0610016070409a818d00d639c47dc8e6d0a66128488e95cb20c6569483641c1812201ac0558956831b0314048c0ab0122031a07ec11b0a6605ec83e9405036d0246035800b00c2024407e818d0382075c85e8fe10a7205d48d687ad1b09075e030800b00d6024407e818d03820dec0b792a30156028c3c3920303ae14e47eb830902ea2eac0d88247022a44ca0ebc0611b0a3f5c37f8a5730f6155c8328fc4838341d47dc853909362d0c49581c120c506360308f1d1e263b1477a853916d103f6048806b0016018407e853f008a483c0c681d706f6053c0ef8fe1213a05d4acb918b0f121e1c85891cf24060f540378a2f1b0a08d40d841df829e0dec03080a30f12473c0ef81f5034a12148c583df2336422ca27806f046b19648e941f5829e028c3c392030f12211c1bd80611b0a06d40b8960d1fca1c8c3b141df81461e1c9018061036256fc2a641d780c23ee40ba81432a921e1c90188af313e22920c6c0611d8a3bd40c6853d1e4106361bd88ec81fb0244035800b00c204d490780fd031a0dec0a780a30f0e480c91781b10a6612148cd9098831b3ee473691a720c503f60308ec51dea0ecc78c40d580c218dc7f083b321850246035800b00c2024425980d5019a075c4ac818d217a18dcb1287890f0e1ffc90180fd2191063603081d7008a12cc20880a30f121e1c3b69203224e077c1bd81f502e206340c381b5231614a429c90a723d237b487941f5a26259da0efc06120ea14e4a0a906307b608d20ebcf1d1e263bd429c86ff02a6075c0ef84cc83af054c1bd8843108a1ffc3da831723c6579a06ac091082201ac119409180d6002c030809101aa25640eb81f5217a2cc486141f580c20bdc05187872406449c917817b21726334221844b058a42620ebc06106a241d206acf1d01aa3c4a048c09100d6002c0558045019a057c8378c2502ae03b46ee810d2786075c4a4842301290246035800b00c2045404884bb0a7207d478e8637312e488a0fac539097604540fa89592c4a602c3c3920303720dec45241f58a723bd40a9895d03bf110c22582c51e01035677a8e6f1e31024608a806b00160184055811f01163c4c83a895906f6028c3c39203037206c429482f702e21044834408b895a057ca148c251ffe3bca035c00b00c202ac06a808b00d618140b380c5063a024429c81df02ea051c1b591a905ea046c74c879503e90bd68bd82f486d702ac130824b149d077e0308e410236077a048c0611d1e046c048431d801602ac035816704c20314302808b01aa018408a9591229e592c26180910a72077c0ba84c1028e293c2178a4b04d2296a0efce4107fa3eaa048ce8f07fa4142035c08b01aa002c03080ab0446031c03585390122077c0ba91ad09362d0c3d68983063a110c495431d858a42820efc0611fc2602c7f241c188860b12048c06100160354045806b1d8a126c78e809103823c2a048c0610016035404580910156031c0358ec5008a0f54af6806f012a16ac83281df1e010c267898fd7323e429a0e0c40700c64cd2048c00b01aa022c03080ab018e024418e811500c2088c184836b01be0b140e087ad2fca06cc2a6c1751fc90706030878323fe0fdc0e0952f1f890fde762949d1e010dae047811500c202ac1b581751d8a58943c3920303720ddc13081a886d706cc52c8a4b0f5a10bc3c18a5b04d209b4b1295e91d890c261118f131fae05d420640918156031c08f80910016035404580610d6a064c1b38309063b14e4035d0bd1e2601ac7eb430982e2023c08a8061044606cc0d487ad01be1e0c16285af0612112c78081c11f890c26789956b2125088e111814702a23b12111d8b31e25024605580c70122002c055826100c2022c09a819504962b7a045c0d501560334baa815d298e022c02580a9044603b4192938b22a6297424c42238116012c0ae80a9018a) (ReplayFast.packedGroup 6 0x471417681450eee0f8492c410d80c23b149f9845081230314045806b003a002c03084110cd20f7c492944f0a52088c048810d1f8a424c8508175235a1682086c10d2a5e1e1c901806102ea2d0c0da83832181043601f80611fae1d9c973409180c2088c7628f131e4205d438683f68117002c00e806b00c204d40bd80c50122022c12e811b10ae0432048c061263604d465a8529040e02447e290992196418a048c06130e644740488df511b105ee005801d00d6018409a80ab032a445c1ef817b196a194412e956b232e2be4299932d215905ee035800b003a19a4055819507be018409a821d02f5097603081351f8a422c84c949b2c5e0ce210ec8f515f610946058b010e861cf43a58afd15fe593c576417b86ba3c82035c00b05ea0b3c10e806b0cca17ac05582f72236185c18484a7095e12c40bd931b1de2029c1c583d3115e25bc8ae871b01e21a8cac8914f2b26130c12e8c4d071e09a45ec4309801617ac0358413015626041ff42f780160bd4167821d00d617ac20986652ac202ac0bd809700960ffc47e835307a610d48c042f5843a002c29f806b082619942f580ab05ee05ec04b804b26360ffc47e83530a1e10d4678927f05ea17ac20986652ac2460217bc21d0016104c33285eb02f6025c28785990c990bd688d861704ba4d5c8ae9591014e03c2140c17f02dd087600584130bd605ec04b83ff2636012c0358665003a02ac14095cd0382087417a911a843b02ac005806b02f6012c140821d059e070420985eb012e0ffc332801d0b5216fc32686e7097210e421e8875229e259a0e0c09720ee104c2f583ff0cca5584ab386170e1e070217ac617014e1b8425c896d08722d82140c21d27e9095e20985eb012e0ffc02586652ac205a425499071376259c2cf929d193a13aa10ec00b02f601ac2a081c7882617ac04b83ff00961994ab0816910aa12a42559907175905ee05580c700d7031400583dd00d605ec005801d082e0f7c10e81c7254605bc12ac38b03bf22bc54d41c7882654941ef841709da01142f586652ac202ac12b814102fe155c2b5857703be5c8c17a801f12ce220c2d58095023e071c39782c111ea05d46e48d3d2ca6360a0e3c529082619942f580ab19e2194c12481c704aa185414042f58cca17ac28788a3325a33c212bc3df008a19942f582572236185c388833b11225abccdd4257808a64cc20983df0bd61994ab080ab0ad615dc0ef88a32e46009c00f8967192616ac04a811f0582079c12b88d08503249c1c18fd11fb23b1ca218fc684af23d40cf896a84ab19944bc8fd11d8e10cc7e34235803e009c53f421d882619942f585070a260ffc8c88cf0838f05d447795e882ff19942f5911b067e185a035c06b02f7254c00586650bd605ec0b5841709be05fa0bdc00b015600740ca821d02f60f7c1c588af046a05d40e38a52846b00745fd8a9b029e39b4a478fb0838f05140a181c71cd905ee055819507aa0e2c4578a9b15da05ec494814f1cd9087610e81750e2a19942f58617082655841ef856b0aee04b495f88f507fd087690795250cca17ac5fd8ce11f82523c7de420f80c23f5c7e298731c81081e11a8e7083eb141428a887483d3159c4f3858f14a5077e20986650bd615dc2d3891f0d9d075eb5587f72bd90706ab083ff20ee55744c5417faa161acc30b412d84fe0a0415282af071a0d1200ec00b2d0a04b400e409180c205fc849408b80c23a54a478e86803b02ac063800b07ba0244030801d011607048498f01250e39f20e0c061030e38040c6d4151d1d061e0308f1330e6385a0bfd11d2171022e005808b082214fcc548232811741bc0b880ab02be531c0308091003a002c612808b057e03f4200840f02fe422c84c945f1cf905fe030803f021a523cc288e94821b0184743911d215903f6256809b07fe25441b2408b80c2385c780911d1e3100760488061003a022c20784110ca203f434c844b0d7503f6030817e81170074048800b00c2033404584b301fa04348498f012c4a1e243c387ff24060952086c10d282a002c25982ff118a0504a9787872406024403081c109660bfc462814107ae2494899837b0c4d043625982ff118a02440308f130a72112c0868f0b11361e3c8ff88b31e410436048809b05fe0334055826107ae0dec125862f094903f604d87970bb212cc02280cd00c203f4086909320c637346e5815d30ca324c7ff81870582083c1c895ed2115043604d87970bb250546f68def20ea087456b905105d606f4b5c40fd89660114066809b00c2351c6a28f131e023bd410e815d30ca3b9c6498fff02e2061c02082c1041e57b478594cd263d022e022801d0122018404580fd021a424c5989098821b053c03082f7007e54bc3c39203021a112c6cc869707aa01bc1258256821b26ac85c40fd80c20bdc789865101fa3c62045c01d0122002c030810d031a424c8318dcb01161a620c6c09100160184055818d028225640a894c7011607020c6c00b012200fc03080ab031a0574a63808b0382112ca218d99215907069e490a68117011404d83b72d560f54af68c570115063601f90751cda112c6cc417fa172523c853410d808a026c0308d471a8a194477a96ab2bda022e10e8d92803b026c00580ab095a063417f817f019a057c83780451ffe10440458ddd2d6a0aec08680ed278a))) (q (ReplayFast.packedGroup 6 0x1d2c0a6c743187d04d620986650bd666843264133af461a841ff412789360534be940ad8cc21bdc7da40ab8cea60e2048c5372df101ae656884280c307ecbaa863280b30f4c14e85990cce41ac026d1070b99002e37b92268007000cb42804c800701840058003009a024480f80ab201a049c72980592982203440b877f00d63b5c8198ff327be18141ce8141200201dc12597f6809b018400580032052013480683d925363fcc0568e53007204cc76b913d0aae085c0de94df2d4e5212099c00b000601840568e53009a403494d8ff30bd247b2056c00300160184056800b00c2000c814804d201a4a6c7f9809120ca155c80f803d01421e24436934320590136005809100c2000c80f9029089601ac76b81271ca600eca608813102e449c3bf955f29664c341098ff3022a5ec480086ff1bfe4094208804c824f0184005800300d602b60628ed680d7002c04880610006270480f4003800601acb45813480d705d409380030016066c035929b2cf63fc2035c00b0006049c0ba81350336013c048806b015a07042f0889b07e61e3c4cc813283833fac5e18217049600e42ab97d729bd066e7288e4b25360fcc722418787b248fc209805309322f0c2f9872d281d05d60018135079a5b0c04b81270156066c47e84710cce0fa209ad117024f000c0249683018a000c8328557001601aca928135024e405448e8ff0824f002c5ce998d1fd501ae94d800280c7199c209859907a60f143268c9926ed000e00580630006049c0358e492b9a05d2093c0910016000c80380632016092c0c380590fbe40240938175acf63fa2093c4130c0a214c7fb8077089a403a001c00b00c6000c04b84130bd60ffc24981c102ea1994055812729822034b3d93c100f23faa093c00b00c603140018097082617ac1ff8493038205d422586650156391402081bd049601e4725905d1c9e1fcc03b812732da395203cc4130b3201e4b1b41c1818a02440058e4d2b9a02b6b3d8fec809b214c03b91af3129000e0268063018a000c00580ad1fe259ec72840ad8896002c2f080ad29822054436908102674cdc7fa40ada1023912001c04d00c60314001800b1ca20164a60824b102a20343b690ed112a02b430283e3081605c4946902329de5d9a001c04d0896018c0628413001617840e0800329822054436876d266e4bb4302885300ee0bb445240038bc2104c0f783a5000a000c3028853290a391c03b87cd0f3e04ca0f7c815038f21b499b8e548383178422583930016070401d94c1102a203440b876d21da317c3bf955f04965214976821318ee06ec17581712e425c148b041c18bc20e4c727824b0816125462f932e809b018c0628393082602440058e4d203a59ec2f086671fda01343028ffb0382214c03b8a7505da408438e92710cc230da0e0c24b0156406c18d83a900ed05d633285eb04764f7c778950b0282155c37886d680d70314031c091001602ac0318ecd200e02d4802806b277e4dec01e81551fd2240c7fb40638156031c0ba81c10cca17ac055824b018e002c0488ed10896104c1ef95251d9e101c03193c121ee20343c8931f074620740208557077a3b242c690fa82eb02ac06381750383002c048952513824f2480841758122002c7688ed52a4a3b3c2f08ed9113646dc99b4091812205d40e084a70a7e5e6a0bac061001605d4048900d038205a406292991ca6110c01d967b04960e947f98815101a5884288876d21da400403b91fb11290706030800b02ea368c04880ab204a102c28c80c500ee394c250805912fe405c46c86bc82eb02440ba818d82d2012c45b80c5320d05d692a80910156063403e817502f7012c0bd81c082eb063403e8091001602ac0e3900902d21464401817500ed071e0c6805900fa024400580ab02d2146440181c72046404ca5984071fde5884736915f2661071e005807700b2102c250897f266a40520c6c091001602ac0b48519018a01dc727897f1006392a0c3c0c51c9105ee0e382568123445c030800b012205ec0c380610016024476b818d2106405a0c6ced707be513c32c853f08222494af685a50b6255ac3c4886d205214fc253876b2dce3fcc378802906aa18020c3c061001602448128187201a0f443689016830f018400580911dae4094205803f2ad61e0487688192606405c12593d5115601dc2ec8b5682f7483c806409181560244063417592fe401209aced51d920fcc7674091a41e0242086c09b095a0ffa048c00b0156024403b841302ea24944a995250a5204d408686650bd6002c03b956b19c21a743c0901315e63fe20bac091001601dc4a99525026a01ac00580772ad61e04876824b27924f54809413580163b4c4bf8ece821b402456288df20090246055808b813612b420983ff0bd616240fd406ba0162e74802401d970a2e641358b5c8017002cb42806b003a002c03080ab0122022c107810d2636081c09a909320c614e41bd8c7111f504d6c39817500c23a3c09a9074821b007403580910116083c030817b00d6022c00e8061044602440c398830319022e048808b003a002c05584a7021a012c0b49907082214fc0f7994a821b0074045806b0122002c36a8061021a3f140bdcf01091e39f2086c53f00c2129c086817502f6604424781430f5a39c4c508e9c82f705d40308e171dea04d608d803b1846) (q (ReplayFast.packedGroup 6 0x23ca445c003111524a6001964c924f000cc464925800635b2491c0031add247e0018d5e923b000c68b491380063a82486c0031ad523ee0018f3491f3000c71548f7800638b247ac0031ef923be0018f2c91db000c7ba48df80063db246cc0031e85235e0018eaa91a3000c6b348cf80063572466c0031eed232e0018f629193000c79348c180063ca2459c0031d3d22ae0018f32914f000c70d489d80063caa44dc0031e4922660018f2e912f000c752489580063d72449c0031d5122460018e24911f000c7b948878006389a442c0031c4121f60018cd090eb000c7a548678006355a430c0031e91215e0018e1e9047000c6ac481d800638723f7c0031e8d1f7e0018f3a8fa3000c75847cd8006380a3d8c0031d651e960018d188f3f000c798479980063e023cac0031d4d1e4e0018eae8f23000c756478f80063e123c6c0031f191dc60018f448ecf000c7bf476380063d6a3a9c0031eb11cbe0018f388e53000c79f472780063dc2386c0031edd1c1e0018e228e0b000c7a04703800638a2373c0031ed51b6e0018f7a8daf000c7c146d180063e1a35ec0031ecd1aee0018f3c8d6b000c7bc46b380063e22350c0031d451a760018f548d33000c7a9469780063cda335c0031ead195e0018f4c8ca3000c7a7463d80063e2a317c0031c5d189e0018f688c47000c7a845e98006333a2efc0031ad117760018d728b5f000c6aa45a18006358a2c7c0031ac916260018d128b0f000c68a4571800635c22b4c0031aa51516c09942b134d11e623c8a0d1752121c5cf447988f2282c2408ba288f311ec23c8a128a13042c8ac91fc89df2e3c5c38487140d08760a9821d0ffe1ff4421886b262d11165848d5b231103b6010801501d90ec6052840308ca14ac24a87810f0e20acb4691271b2a13f42ee85df2676668c2648361088a547a0eec18b294904460118551299d043ec558a991f7613b48cc810f190e28a457d82d5091231ec2858c8b06c2044434786ad178e3224394965d115104467dd850b0a12140c643899523320aec1598fbb086e1b1ca27845f00a60ffc08883b1246a4f34c0b81dd2ada2fa40e58c15185e2f1ccaa8c8889cf11ccc5b846d1f760aac33a86cf31550fc64d98c0b194d0f8e1f184bb00fa038477b43e380060314a2784bb00fa038475683e30de20fc47c185db23c200fc9078f6a87e3000c7a08715181214f47c343e38006513c0628ead08620f8c7c183f10ae10f8e001843107de139c0a084e30886513c0628ead01461e2443690ff0aae4ba48cd8f6a81c3000c02486590cbe1974a2780e10862031420083ef07c6139c7c580030cbe188438a8709114a0e2c3988f471f0e3acc1bd814f119a0f7454f8aa71ee2188c27793b92a5d0f8e02480030cb2038421880c5145e513c32e865f01620f8c2a285710ae615a47dd82c51ee115ce00183dd1e7515c600183dd1ed515a632c8a2f0ae211942b4457180060f747b345698a66483c0af819515762c0a2a2c003241e3db21f1c0031f163d1c7c383f10a661c5447340e180061964a27865d0cbe3e2c7c3840901c2031405840e180060f747b8944f1f0e3d1c070814109ba137c1f1971f1e69038600183dd1ee235dc6ba8f4701c2417c38a88a5071622bc0a78a9a81c3000c6bb8d750886136c4a880e10c2d0fc61f883ef131110a62148c7880931514024854d8186000c32e80c51d563cfc61383831f01012600185450a9a01242b48f7d1ed219a4001862104c217941268b65018a3aac79f86e3237a1f547a7823924cd15a606185448a9b030c001865f1f010126001804901865a0c7be45458a8a197c74845458006389c2a2824d04ea1f543c187c92c3a39740608e112ad64a6c73b45459c9a0e0c748451586f63932260c4c107fd1446bc091430749141e3ac8c8089ff1a1c33985731f350a86025815b054202a212ec4bb114a14ec12e44c186e612fc28e4131842e04c21fac683096212fc1fa851c897f12c437283fe894b1a1c2fa8352891f0584117831a88ef197c2f1447187260e548024451aeaa1262226c65f2e2510d607780f1019660ca219c0a321ce555a211d4eb22ce260a192c3cd00a60c942b8440b85b259448aa89a0880f0fc41fc88c487fb2e642158bae87ef026c87c43f395962cfc0d38b2c87d341941ec8c9a87c714cc0bb952f0f021e1c415920309fe50f48cd43d189364b9a1e2d8cd23b6654a1dec4a1104904ae48288a70492197413a963b25ad004e411812b00250ece8a784c28753046cc0043a3ac1248e4a60439f84922a321cec29907210e6e3f78391849a197443691cf0eda43fc139910b0aae3e721c7c00526510dae20497c286bb654c127886486ab19748eb41d1842e00e48dd87bb03a10d4632e99532e2e5dea192c455075d04e6b658139026e0fe45a8413da60224c203dc04b012e104c0ad80cd0966214c3cb841d018a02a409e85f1064a03b48a781c900f50c6e02580c506350c76332954a8613202488d42f7813a2edc335870685eb054438342d18d563762164c59327190a761c9932481ab4c6c02589bd0476035212ec71d071622bc45282578dee19849418c5484971514b4c422387161c74552421d86f61bfc18b40f98b3603e2107ce430df238d2103c63d0ca507be35882c883831ab4164419b882619942f585b30b7e195a0bac2d11792) (ReplayFast.packedGroup 6 0x74405a88c085a31814168865d03a2020444d89490cd50b460e8808102c2093433596ad2e2e60ea127c1d1049e19743028019227a155c12690fd10de1f6cb56866a849f07440408351253621820e8c1d1049e4a6c34b424f818a360440e41d18fbe093c0e8815b0fbe0e4c04080970c0a1cbc20399530f2e21946e0870484cb28d431141d183a21974062824f103a1f7c34b804f1786085c01c87be849f5c3c34b41d18c0a4a6c3978081018a654c43288691022093c46094c1114d02d6bc78752810302d4062809d0102074413288570cba5884442855b2f1e229a132c09d0102074405a80c504ca197408d80190cd614f41c198072b224414c794265a536588413287530cba156cbc788c084cb046cb1080c50c420b441e9838b115e28648a7959104ca2b22168c65d00765884168876325924ccc3bb82d51cd90b4616883db1332611435a43db86f61f5491542d59332203cbc08be107490b461bd803b25921df48e7922a83a3027404080b5018a0124328811b2536189c01d81d1111e101402f92c926661ddc3ba877b0db6203c40c92030822214c30283a511de2254a2d88ba83a3012404e8081023618841e98605112a0dec0e8914f2b22099490b8ac883a30e2c50c40b5ae1e031405a8d8124aa1c1a0c3c5330a7a1b4205ad70f0092189c01c804f1786197410b8557206d02c624d854280cf0744a0b401980320f4c1ec80670d7a5c3c32b40678cba176c02f8d8110ea00ecaaa93330eee188c4cc880f29820e94328844323a100661ef88572e1e0f643834005830e02d448980b111ae1ec403387930dee00143e683df00321f441c18261049a2d745f695cf17a9001605888d7000a224c02f94c1102e1dfcaaa8912800b061c05a82d108c200143e682d50f61001605888d708960b4423080190fa2019c3c98187226604544898539227e123400288bf10650d8601d853906c10b5605888d70076112c29b82d5227d0b4600c87d10162235c03387932d561f3401d87b10cb61bdc2258510816b4a6c3ca4085898e20f492640198b32019c05881870b0e1e940288085274202d4055871d22121a8c8da82a9054e089422f843501e60cfc00c40b580ce1e4c05888d70f621bdc333866d0169021603387930162235c3d886f70cce19b404280b58cc23222042c59901620f6c294879500ce1e4c46b87b10dee244c05a88930cce112c33680ab0d621f3401d811b2982017c420881709361dfc459808505a2509a358c5990f2a019c3c980b111ae1ec4333844b0cda061c11385d70afe198422f8c6e8cdb10ac1edc0670cda1e541ed84130f2602c446b87b10dee244c29d86d887b719b43ca83db018d19b633687cd1226019c3c980b111ae199c1ef85390f621a863308c7a8cdb02c446b89130cda267c449466d8076244c20980b111ae0f4c3d8853b06c116263568be880f31bc4be940678b121f442f586650162235c2cc879500f2224c33687f300cd19b60c385890fa2199448188970af6104c05888b314ea244c140837b07165e222ccd29b030d162631080b111ae061c94d86690f2a0984225824d32de1f3411383df24d622f45948be48a8f10b42178c7c89fb31d42158ca0878f1994a7d40b1897602c43e8866709fa1e4c2f58079078d13f60c3929b0f2a12ec05887d1072613f42f087cd2a4a105c4a989130116224c294879130b622ca27ec4bb01621f4427e80b5112513f60c3929b0f2a00ec25d80b10fa2244c1cb93330f210f5e272833709c50b5608d8912830f0f5c3ca85470f9a0f743c983d925d2155c16a84fd0f22061c3e880b1092a224c20183951ebd151e27e8791030e1f4416a889308ca1a8402f89912a61061e2a3818711ad151e1eb92550f29061e35081bd07ae1e5416a889309fa1e4420183950b0e1e9425d84952d0a1e4c2f093290492061a27ec3d70f2a10441ec8bdd0f621e4c33084fd0fa2031c3338953058a4ba446b86b10dee090c49a8be9177513f635083d70f2a2f743c987b1016233a4c1d406780ce1e42013c0271b650f5e350804107ae5dc43c943d78d42010416a83d70fa202c498f8bcd10290f5e4898893078e235c033844b0a724c7c3c888130fe6449c26388b2878f17ac20988931226043445983970f22065429984a102ee082c23295cb112e1f341ef804502d630b457b439792a6031a1b5c15d01e10d86a60844b0236205c89f877f08c2555402b83c6801f003c6e042d5818e1a8416a83d5081e57ac2cc87d106c21e541c983970f2212541b54397881e1a841b0879507aa57ac2cc87d105aa112c489853907ae22cc2638bcd10850d861ea840f2bd616643e880452d064ba43c982430b4a098497942d5816254943e84067889614ac24a8589123a11944b88065074a000448993bb26b2207c0ce8837248d01962328403089614ac24a880d102620644158837224e4eec1dc8d9509fa122c92384c5000e019403383610da61a4416a968d072e1fc42a3866c92e3125488c953a92df1bdc29d866112ea2adc19b8cae92b365a49b344ff847213fa3f3c95111b913fe27f90d117c616143f3495787162e3246ec09911b904c689687d30261252637b806b24f9251e3308fb492631434ac647a181461e243b69483037621b487e87a10aae35e2497c53d0cc225c2001c0031bad24ae00191a291c7000c47148f38006)))) (q (q (ReplayFast.packedGroup 6 0xb24703827d1c8a00f440e84150132337466c97352e6639242ab95b107b2115c1d642c98182207213ec27d1c8e20741ae823b1ca201dc17685e1237e483472a427d903a0304703827d1c9a461494d840084fb20740608e07082a026466e8cd904fa00fc1b8427d859208ec728881d0182381c03b85e1082a026466e8cd91caa199c1da92f91c920eac727866125aa155c1f283d31c964184406827d260a4afc4c58443053e16cc35b43e59caa393c2988667103a578c2738e4b07b7119427e43ab894e14fcb73437192963922164c2c919ba336497c876e859301dc726849b0476394437885e1103a03047039185059202943c4878710da449c30184cb0aae110c5b683aa859300fc94d8e488477207420a85eb0cca08ec1b88829012602e4678423d8fe61c441648134847719942f5823b047a186440e899b1c9a1fcc41483db018208e47038e4702aa0f94200d24b1c910f96726881d1c9e12dc04c8cdd19b20154a0e94710886392c99d896d263220ec4cb97e287b719942f5823b047a186430b80a9047e0cac0bf966e847b207441484b5096e0f6a11dc23b047a393c2ab881d105217ac66e8cd719b633640ec857b0af2393472280631c92392c0208065074d08f640e8cdd19b2076440e8415013219942f586170f5208ec72a86190de2393c03b88291c9a12e4961852d22f208f470396fb146639221aec0c11c0d08ee1ae881d0132105448585eb0cca246417e87a700ee20a466e8cd91caa0f9411d82391012381c1408e4707164a04176837d15210f962f5881d01321e9c72688290926199472283e50c2e1bc4b4285371c9201047db43e58bd6207404c8353082a242c1edccdd19b246021aec81d013217ac1a984151216337466c87c486a30eac1ae830d06a10eae4e08e4886bb2074192929b26fa39121a8d6851ca10c3672a83511c92393c20487250cba4a6c1864351903a0304703865d1c9e1024ab5878910ee24f472a4325828247c417a430d8c62391217dc81d082a03047038e530cbe102416a8e4b326a163434f42d589da0edc23284e707e10b4620a809918150986b1291292d31081e94f956a839f185c2d381f282f7197cc95413180f2006436b40d5883e242a05ad64305fa0db405e40a9818201e2053c0491d1d01e606280790152104c04b85eb0cca029c3d387f30e5223bc98d889506f6051453a82ed071648ca053c0790152029c0bd86da80f3029c03c931b1cda1c1406287032d160e8c373407981521fcc05a804b26361cbc8d780c50cca17ac04b835308265584485856907fe124c40e968323021f7c03c8616816b5a2c05487f301aa104c04b85eb07fe124cae680c500c602d443a87070d7a4c6c413875281ab4c6c44540b5a956514c42b883f00824d4a054c0a7015217743c7857108224c6c40288cb0ee222ac0a280b50e1a65743b3849b015252ac0e740b581521dc498d88cb012e104448585710bba0eaca0d95c1064a1d9c47b869d104e2332053c0a9014e02d4b45870c816b029c05a968501aa230498d898f0ea502d605396850fbd029e27680b50262029c39480c502f5029e05a8131014e0314276817b110d029e98d84ed00fa081c053826100fa03540a282d0840f13b406a81952636199420985eb2a1653c444a88ef06f605dc1038ace814f01f4276931b014e09860bd8894814f029c33284132636035453a807d09da065413082d182f623ba130c17714a104c627680a90ece53c498d851902d208ec06288cb0ee20654455869d11ee0dec0a28177042e294c6ad8a4a816b02a4098931b11961dc40a980b5039f031447b4131826214ac06a80c5103a00ec98d872f235e4ada098c52f026202d498d85eb012e104c1ff866509da03540ca80c521c622141bd88a7110a29d41768aeb15d21de43294131a636035444540b5892a52aa054c131016a073c02580a9137a53c498d814105a20b542ab82fb049a098449480770d2e08c410b87b684c30b441268131016a073c062804b263653c4054814105f61884130837b088a085c1d1865085a302d402580a902824c6ca7889bd02620b440e742fb816a073c09893df028226f4a78931b0af60b54168c2d10e5d0b5688797a30c4209841268b5912520bb41d188ee85a30d4444a41a5943230ec0d28aec849f025c04c800483a32cec39f8b38839f02d40628097263626f4a788049114e22143108261049a0f94176840102662d62098c0b50c42025c98d89bd04c25a2c63887df0ea62304b8e82ed0dce2d64208890b05f502d60628131016a08f444281bd16e218ba098c0b52c3a44b43e987cb0f7646ec0de824d02620104053862104c208f410b910d04de073c0e8872f0d760c341e98a8483a35e5c05a4131816a08f4310968b0e0e31c43a987df0262508205ac0a70c42098411d823d0032025c05a968b125502d612688610d2e0dec42b80b50cae0f4c08d8bd52492285205ac8610d2e00ec99983a30c46194420884a7179e046200cc0b50cba178c0e880b503960064062824f0aae157c89e8706849f35ec05a422f82a614e460740b5849e074404082d1016a08bc247887507462182117c0b505a219740e88081018a176c442885723ba08bc38140b585a2020406280b5110a0d7445340b585a202d40e8808111160b541a8d7ad11910b560e883a3010102d6168865d049e) (q (ReplayFast.packedGroup 6 0x47f44eb82b70e65132e4d29170897300ec9b044b18bc25fba190c6a30e2d09761b18321176506ee368825d037642bc2588f1b006e47b43c291bb2592409a258c0c10da109760618e9683771b440618e970132030478d825d2176569484d84b1218a47b43c4886d0eda0f4caf19595326a431ca28905700a21fdc0dd88b889631b440608f1b204e097485d95a5213610546fb8df901fa3f7cacb87890eda030c74b811b3002415c0ec84b9218d097636880752c6e1b440618e9701823c6c81394eb0f12054486384cb20ae0974a3884b089971b4481380c11e3605449be90c68973014436880c31d2e030478d803700ea093488581bb12d215ec7ef8dbd3026229212ec05110da4314ca9839d04b912c6925909a83a307443ac874d16a9083e107801911ed117e1ff835309624b7222bc41501320fe45b184bf0a4d083e03c88f88203040470280c1114d0406080845f04fa54bc3c392030f12211c22b919b088612e471d8e430a7a0e0cadf8115090e132c71f876b0cc238cc3b2973d041d132e45384151c86026466a8cd303b2541c3348e410a7e197c96d8e3c8973117c225827c88af117c13e88a708ae38ec0608e05089604048cd4457914e115c71f80c1085610b470281011c860e0c330853d18a22adcb158bae88af229c22b845f04fa33544538cd303b219a4720842b06a21c547218481871622bc32f847d8a7a314222fc3d9114e03047028e4308be472c71d8541301645ac3348e3e88bf229c04c845f28de38ea22fc8a701823814721980b2d0a38fa22bc0c11c090f969be8e5e87af105404c8ba509c509f60e384010152383422b8e7704fa39f438388290bd60f941eb8e7919e633bc0a8845f096a12dc13086f11759117e13e8e7d0e0e10040548e0d08ae39dc41485eb07ae39e471b8177235a212403183391ce9115e200827d1cfa1c1c6798cef03b1100638380c1038e39ec70685e107ae39e42008e3704fa39f438395490f02418422b44018e0e03040e38e7b1c1a17841eb8e7904fa39f438384011cee58943c0968d08af39d4222c0752c6d100673d840107ca09f473e8707082a02646798cef095a043473f85f30be20e0c3309429129a47dc1218f652fe22e32200c27d1cfa100473b81fb0e0e071c73380c11c1a053c051878121d60f5c73c979f1c6d100638381c71cce0304706814f07ae39e413086fb1cfd0f9613e86671cf90f5e13e8e7d0cce1c1c0e38cef19e609f473e84451cce0f9473b8e7f0706100473d866101320794253841523ee129c29f942f25320f5c19f8b8c87cb1c1c2008e7b01820f94706444584fa39f4333840105fe39fc73d87070182091444f838b086b19845c644018e0e071c13e8e7d01321fac73b853904fa39f438380990fd639dc0608e0d038e1fcc71b85eb082a242c3328cf319de58943c391272dee1bc41da43e5838e602c73f427d84fa012438380c107ca383213ec70704fa0304706427d84fa100471b427d886a399c13e8e7b0cba5e3c0e3443584fa39ec2ed81c7080238dcaa48781086a63e473c4435838e09f473d84011c6e050c21986f10bf509f63838415013233cc677827d1cce071c2008e3702864df427f8e5884fb09340e38401029e0dec71b84352e2a5fdc17686590ff60c5c378827c88031c1c20a810d038e33cc2008789014602843fa814f006a39648378e672e220a640c290e5129a14942a591c28803100473d865d038e473c1268275070639fa21ac445086a3832222c0c10e0d10d671b8529038e0f94024853f1cf239fc20498090e4a14021f2c3e5038d1006383841519e633bc07e427d838e32d41d683d904fa33bc67987071cea10540608e0d0802012421a8e790a661194a2380fd1c6d10d62008049075a0f6413e870719e633bc3f3942e8803071c1d683d904fa1c1c0608e0d07cb09c473f43b586a62eb21d6d16b061909f60e383ad009250541d68049196a09f4060844b0769010622585391996331c0328971263e054c0208e0b0dd23822058c049038e09f40608e05028e179405843b5838e14e470c865f12ea325c5919199313a328451c8481165225921d6c1c7061a03041a883719c3214f41aec1c71c320e0c32f862118a20d648a84351aad65b9c3c283f9102224e430b430d80f2031a17dca0f141a11f4509427d80f21f320e3c81d04fa10b421580551c9e071c72984150132395460587250cbe14c465842c982ca2eca13ec23b00aa393c0e38e530cd2395439282fa8477071c7298055061a394202ac1c71ca620740608e0706a2393446e85d900aa392401f823b1ca219748f086f1075508ee02a8e49103a0304703969b103a071c72980c11c0e0d44726824d00aa3924ab58789239e50bc38a8e55255a391a02ac1c71ca620740608e0706a2393429f841500aa5a1c7284055838e394c40e80c11c0e0d4472684f3103a071c729865d0182381c613824d028210cc9be80a31c8a1e2402a87a10eda391c1829526838f0b24703835d1c9255ac13e8e4d047639442f081c686bb09f47268e07047639442f0929b1c8a1fd40e3c1c70f1109f61ae823b1ca209f41f286611ca909f640e841504fa04342f98cdd19b210ac319435d903a5b4c13ec27d1c8a0b24703803d1caa08ec72885e10cc20d7472691852fdd0d761648e0704fa391401e835d0f1202821aec23b1ca2) (ReplayFast.packedGroup 6 0x1403a95e3038e385c058865b1c324bc41c1865f06b230f2058c09700820f4c00295e3326a1674aca8669016104b61e995e32b2a55dc151843d196e4bc2058c0971c26385c0e38e1910f60e0c32f872517fe1132026c099082a0ffa020c0410162071c096853f009a33e467a94432d0a09f2026c669016210ac0cd812d0a7e025c02080c7013203540e3804d0aae15e48c0827d095e20a4b2980a6809b06d4058842b0cd206a494a804d0de2077c15d82a92212437a0efc0b1025a0104642853f012e031c04c81c708561094294866904560b9c2e6820f07fe143cb428619092609f460881751d2101360da81a9252a19a4058842b033604b429f80970082031c04c80d5038e14a41da85eb014e48ec0ef820f0099077e33482bb055201cc86f925f03bd06a633480b1085604b429f80970082031c0e385290bae17440d482a900e6166c106925f014e077e4828a3302022d0c13e41a9812e19a402080b1018e026409680d50a7e06d421585d703be17440cd81c70a520d748e6820f076a186419f81a8841f17ac5e841a98d464424b2782a70352083c88d825e841f18341a9855104be1f9434641dfb12226820dac0b1025a14fc04b8041018e02640e3842b084a14a4334939d0af609f410793a103be17440f691c3047255acc2b88af07161e1c90181b502e202f4106835d043f05bc54d41df841e02c42158669033604b429f80970082031c04c80d5038e1094112821f0d9e4424a1d81df0cea0ed437482b723fa0fe41c59857115e149c54d921f2df9083e2bd8669016210ac0cd812d0a7e025c02080c70132175c2e6820504aa083c0b7835d8f2e1fcc5e842558af61ba448182390e22168c34393ca841f071cc2b825483bf08942bd8097018e071c963838d0c7651cc3f98903239a0a040ef419b857e0ab415c82bd0cfe1b04c3190df0af608aa096c097008202c4063809908561094334819b041e09f494d8a330af2133c26d84dd07fe26840968c8329c5083e0e3823d041e33f467f81d902b7056c74a423d8282473461a810d01fa0d9420382ad057a618c26d86e90455083e0e3820f080654bc3c288110f0220ac40c803f0132071c19c846527d60e9408083b90aae110c4cd858d2cf2302c2e688af07160dc4360835c841f33dc67a823d1d11066e2a080b1808219a404b81c7018e0eb404c841507b209f4058819b19ee505474086d506a21fac25388dd115e0e2c7448e870cbe14920cdc097018e19a41d683d904fa10540e3819b041e17ac3f98101239a4fac2ab911b0c2e0a046da838f07060bc45a18e90871f0bc454f420fa886029a0cdc099038e0d443f584a711ba1c5426098110c1a22bc1c5956b08c2206c5c587890eda14f474e943f15e902c633483ad07b209f404b80c7082a071c02080b106a21c54457838b041e066c1c78e9709023a520cdc7151052558c0ec819b09b235f45598d0c871f0d4438a917706e20d7436087d91a210dc6683844d1a190d761ae823d982e08f21aec8a5041608f607e8100841f33dc67a8e831d1207648bb844d1d0d02c61ec827d038e02c4a0a8e8081630f6413e81c70cd202c40538cfb19f23a2c2f58829033614cc232893b194654fc71d84b7096a460430b91972ad608f4243878730ae39ac9018515037102c6a2181c6808319a404b80051c1e332c6638415038e083c70885390162384c24a835d2d0e09f4225806500824c7c3788001335a13121aec0971c1e02c4107854085e72a647dd98aa8163025c707820f000a071c6648ccd049e19a406a80b1085638641c182f31c2e197c1b8838b1646435c1ae86e9021e0ed4642994305c617b42e8984107190dc63348c3c86bb2c8c86b964f021d0bce1278097000a035470881c71992333433485eb0fe60d4c1da8e050f8a46040a382d59b6a0a0454d40b1849e025c00280d5038e383c1078e110a7210546648ccd0cd25a1c13e844b0162385c2f588290fe60d4c1da81c11c0a46040a38281155d02c604b8e0f041e001420a968704fa10140ee80b0841f025c00281c71992333433481d91c2e083c709853f06e1083e04b8ccd199200140ec8e17038e19a4299835d012e385c00284150856386432f816d8e4a0b520b0c0970282051c8f88e0482b7314c74b4113881212542f2838f26e9025e06081c702da221c08988a7028e14e403c88f9012e09f4225949d107e2044a4f88570c0a15d444240978182083c2f4887d012e128c0b680c1110e044c453849b00f223e40e3820f0bd21c0c1e790e311225dd41ca840327b1044e0ad80c100f205b444388f902c2215c08984010bd221f4228415b818205b4443807911f2071c107888506f61bfc025815b083a03343819165241220020b6c0c10d3e10b421581c7041e104c2f4887d00f223e43178661070614f46288c09164605b486b8ab7205e067417988b7032a236a34fc0c1038e083c03c88f90c5e19841c1853d247e10bc29f925107162c8c0b6919521ae2aac57d819d205d17ee12685fa8cdb5e64a60465b885624c2329c2710e4d18ce03c9415000918c69be88748c0747b43c4886d21fe155c1e693a68bf71b8c5f74599807e00dc20044f38822129c27984c08b0f104425384c107a613ce1fa84a509e5150e253841123d24a6421b8dba8a4b2e948c9436d88220a345d9836d2c191406c2391e089e7))) (q (q (ReplayFast.packedGroup 6 0x1144702419b80aa029c020819b04610c56b0c8136846308c402a80a7038e00342218de707ca058494d827c846301540538443001a01041188e9482c301540538443001a010404b81611d2a385c118cde70475058602a80a70082025c0b08e150336003402081611d26015405380971c2a00fc2218d9882c308c42ed800d012e0584709840900aa029c00680971c260e4c221946882c308c432e8443146a0154053800d007e0584aea80a51cbe0bc67368789053b01441ce423180aa029c0068041012e08c40cd8e128463102402a80a7092a176c2218a350726025c0e3815102a63824705805105320e6a0cdc1510475058620485db007e4d8c14e405580aa11640b04173855a0af4115986282c3003402a85412b61015602a844303350566330970280d700340208e93182e3a6a02ac0971c32025c0208e1500aa38440068e1308863584330806a80ab04bc04b80411c2a08c404b80551c22025c0208e15001a384c6638ccb000a178403284451c1d01960328159263d01ae37b806a80ab025c0068e13038e14cc04b8005082a00347098cc9199a093c33383c31c1e3eec2328ca1099e47dc2f9804c801b025c208800d049e00146668cc902c23844253817303ca47dc02a8371012e0034118c6611c3101561b88055012e00340b08e11285e1bc494c814102e6001446e85d90c0221ac43787fd0fb608c4705837b122a49b418b97f51c0908c604b800d02c20cbc7084173812e003470b824d06e205cc32e800500aa058470888dd0bb2332466696d300a23814bc78e0b02d620e414c81190a96154c0f886f104262e84300421d8ce262920b9c097001a0584708835d012e00341b88e092e1e385a0b0c0550a7200340b084bb012e0dc40208e190706198437b821d044605cc0b7421d86e2025c0068e1900aa0e0c29c821d046210b42178c3b06660cdc25e4231843a0dc404b800d1c321bdc3308055070605844b7842b187a0cdc644421d86e2025c0068e190dee198402a83830a7205841278411008208744b78ac1154210ac3d48b2321ae593cabd98aa843b10b42178aa882e7025c006800506e20154af098d11c160bac10e400d812e031c02a800d07b209f48cb844306e255ac3c487ff00821664118810102e62374a17832f0bb21bc48f08661115e4974452417380aa08c400683d904fa465c221817306e255ac3c392030f12473c3b5941500aa0dc420880971cba3a4449795bf00422c62118c055001a0f6413e9197088605cc1b8956b0f121ffcb6995e131a20baca0a8e6b12be3a420b9c055028205448e6929923e2221a006c097001a031a095c13f00425b12006c315001a015433380430cb202641b884113016029c29f84a711ba13041c785d902561e243c3886d239e480c30086f1285e277c8cc814100ea24ba095c055008255240518101028208c430e400d862a0154095800d10de1e2caa496d30201003602a8411062a010c04c84a70a7e0e3c33384c11a1e342c74e865906e213b4aab86f1285e277c8cc8141326a163405187890eda21dc8e7977b02e6442c0df800c825701543338e9d05e2029c0a8812b04fa4a6c9be8e64862b0dc402a84110862513c2948315014e58943c4886d08023a7487f8557025659c413e412b86e201540a884330dea1bf4b12878910da43fc6878d0b10ee473c27694431686525c2ac8e8902020f8424b887100ea04aa18ac1e52bc61044218944f0772101c13e956b0f12473c02a944f06e219841c1919725761dac5cc925104f2110c2ab831507160ccc1098b24880f100467c8cfb093110061b8980b00a90ee60f280551d2234446868e892886126413e435b8cc2478218ac37100aa3994c058e5c84630154ab5962504fa0c540534173984e17ec9be952722160e041bc9649037e1f0410d412f88b209f2006cc2706f20e0412685e52e1218b41f080a30f121e043b690eb0462442c1ad800d115204bc0b987e8871f0aac15b82bb0c72148a1b8c04106e2015474c8e9b0cbe0e0c04b8c271c290dc602088f90132015404b8e1506e214fc74694150ac50dc60208e9b11f2026402a80971c2a340c68084112b6209f447e853d282a3a34b6984a723ee38fca17832f0c6e453412292a882b300040ac43658a562daa1aed25504f90bf637682fc864b10b434442a38a8e25920adc6fb02b509560c5834d243e04ea11ecb8d06b22d920efc38b02de2a7a0dac8dd0c1a04620b0c097000a058402a41a998c258ac55f419ba32e09f20adc53b0213054408484c881ab1ea43e740b1812e031a020c09700820f4c5e5804101aa32d42a0804107a6025c0639595196a19a40cd80b101aa071cc9a859d0b2a649c13e81a9023a19d421f817132ea01d4294840f047a056ca978787240648bcb9288a50e2a05ac27441a993aa65d404c840f25e251ccba0846f0cea10f4c0e83ff02021764acb878102b663e460b8e9c81ab010465a83d3012e14fc06380a700ea64d432d859d25e20d6412f974100820f4c04b80c72b2a119c334819b013203541579181081e32d428183ff279a0a9c2ec80750cb64bc4124850b01620c94c9a853f0a5206d494a99270bae09f422581a8836b015404b939d04fa2d0cc3d81010de21ba409d41a9996a14a433480970b6a1a8c92f99270c6a2e6c13e96fd237a1ba473240b1808232d41e98669012e) (ReplayFast.packedGroup 6 0x1e400c804f00024a6c5e186990aae00e410b913a814f029c035801900f2000446f88d929820e8c40b86370efe581c92782170d3102c603c80192c0e178c34c40a780f201ac00c800102ce18dc46c804b014e237c08d96090f5a1ebc3dc91bb25362f0c34c85570072085cb4740a780d6006403c88d90002059c1d1863680d7003c00280790d6601943b385dd0ae2000402587710a72046c03580a72c0e1a7401c94b30e1a08c45e184430aae234cb9988ab1086131a053c7710ece1acc46586ff06f6054c111406b8ee201e4359814111e6059c24d88cb0dfe0dec9574065801e001403c86b3000253c403288cb046e1a74a5992550e190196000800f049e001403588cd081e0194386877106f60bfc0b480790d66046ca59869d0ab622ac04bc133028a0bb44f792492f1101ae03c86b300ca1c343b894930d3a156c45581450bc20bb4906878c80cb1dc40b499712b4a116445588cd2532082c3c7400f813a031a006c55f30450006058819b014e01940e3800f046209f45ef800f012e029c03281c702a201ac118827d0726066c0a58001001a60b40b0813c812f066c05380650202071c0a880a30f021e240078041012e5b540ae82431186048c297826114f210bc53d85f90bfa086c6e08e63007a04ba10dc065014e04040e3815101461e0400796d5024609840cd80970082090c0ae852f14f210bc53d85f92d1a17f42158789043608ee01e97328437578c72d4123814e01940e3815101461e2400681231cbd066e05380650202071c0a8800f001a010404b8e930a5e066cb6a815d048641c20cdc0a7038e00340208e93092a019431b815b1d3505860068e6d08061114734414b80ca029c020831704fa16640cd80a48003029c035800f1ce2058413e805300020eba080c065014e052c00781c702020dc405383d100c9048e00680411d26019401e9735024609f20dfc377049209ac133837f085e2c4a053c06b00ca003c00680411d1a3a2c05385e1062e09f42cc81bf0f121e04b9a8e5d038e086cb6a810120c21114740421b80d6025c020800f19f6029c18b8e8d04fa06fc3c480650b325cd472e81c704b21e1c901800d1d16615c735837b04360a9c14a8911022a14cc0dc421b80d6025c0208cf919f6029c18b8e8d04fa06fc3c480650b325cd472e81c70f0243ac0068e8b1cd65e7c71d837b048a0964028876d0726178420a92c104365ce474084030fda124c98596fd243e0d8c5c984f7159d086e96082c1084e01c4124975f12d106fe03283172ad609f2097c86d21fe5cbc7314123801e5ccc2ab924080d708ec09181c702d601ac0df8065082a0034020866724aa200c13e859904360d748e68101038e00340978e970cc214f455b842b15550d76007810d32d65c7c83796d50be25ebc6728ced2c35048e007827f05660a94091957c8477010411d84150132003c9f8813300ca473408080a30f0e480c04b8041048a019400688af07162dd417682cd914a6024736406b8082019492a827d038e55ac3c4876d059a01ac71f42cd808210540078233021a50a4b6a85d905d6580c73041bf80ca1054007800d008206fc7498e99049a179492a827d072655ac8de87811cc2512c028838f1c7d06fe032804124aa166405081bf001e105492a827d008201942cc821b1cc601441c78e41001a3a543c39203038e602474e421b9f3e01920dfc00f0462178413e81bf0cba0d720dfc27d0aba157c02080650b3212ec32e81c70bf6309cab58fb5059a0dec1c187890eda442ca9381bf2cda1f0c10d435db07e019600680971c26003c20a835d00ca38441c78e0509420d94a19827d072601d470c85c32c6e385a1c7d96704650d9604b80651c220d740208e150bc210540078e0f071e0d94702987504650d9604b80411c2a1784707800d1c26100c1ca8364871f003404b8e1308060e5400780412e3e38141b2c4a107d6213419c823a80cb025c0208e150bc200347098cc71996003c1b28e0f00ca0dc6118827c86cb111418b827d012e385c0208e15001a384c32e852b001e112c636435d812e010470a803500a2014c704977104f90c5e007823180a60f641d7419b872600343c4878110da3704ca98e6c8003025c70b8155001a3a5424a8d051a120f3474383b10a5600043084161874200340208097014e3a547388e17092a05542cc8364825f14cca9f8c171d110156982880d0a2241e4378985c801f003c097969b012e015470b80411c2a19740028415001a384c12781611c1e3eec2328e1918161c94652842907e105860cd816104f9066e0cd882f012e015470b800d1c2610240208e150bb633240028393289638141e999352b2a163421b846f109e0aac15d839e8337010411d8831012e015470b800d1c26102400780411c2a176c0028415088614cc0b0827d072628d4704819b1c1e119424693ad022a381408694292e221bac4a7419b812e110c0208e1500aa385c0b0827d146a38241c9800d1c2614cc20485db000a003c229819b07a656520cdc051001a025c7098cc9199a0014127846113aa11bc9d6931d05565d120b0c459001f0154221800d0082025c053816104fa066c70a8ccd1992384c70b81c70a5e0f14705800f1076131c118400f8336025c0b0827d00aa385c22180a7008238540e3800d1c2614bc1e28e0b19923334007932b0463)) (q (ReplayFast.packedGroup 6 0x14045818d018a05a41278803000200ec036807b29661b5c99988ec80f7195c999862280db0004036811b0826181403d8e6d06f6025a03dd333131e1d8a036c89926662272001c0130c4e23d4036800100061b6c03d80050e5252cc29986510c0a225418d879b11dd01ee00988f50726168446891ed333a465c3c087850ed615642ae8443088e20648dd86512d12223c03d87670bb60604a25887111de5b5444a81170e5101ee009963700ae555439440038026189c47a806d000252cc328800f00261ca420888f5049e00143028853112a23bc1c5813306f60bb4001871d185501b600988f50c4e01f41ef8049018a199ca928005111e1ca4ab591970ed64aec3c087850f0e110c3288557103220d490182270bae1744364858d00da11ec03d93a1282501ee02281210f3261ac9d095bf028260c2036c22707be01141df8057012a045428f849080b31e1c90198090e4d013e1ea80008027040400280c50026016446f929b0d32248c49284990202001446c824f0002013c1e788fd11da52bc36b40598202001400988d900b21a64302863700da0e8c000406d820201b202cc101000a004c46c80590097085c33640138202001404d804b002601ec3ef40138096004c04d407ba9660166062800080270404002821503960314009800100b252cc10b85572e321c9a009c1670a72031403d8001296600e408d82170d7a23041ca92c900be126c0a387770b0617840de801282cf031400094b30d7a52bc373404b81360404002824f042a08c422e845500962f0c1ec81cb0976104c06286672b6200040b981670ad2085c24c83cf246a117c39686bb0e0a3eec32684650b562cf20b3c0c50002046cad885290cce072c1ec81730826012c5e185570462117422a84430976085cb8c819b02ce641c91a845f0a81059e0b388a48337054c4ae409b820200141278019009612ec0cd929b04620f645e1869710461a74433845508ba48fc2b68539082603141e78499246a035400086570e5a23f437686ef096e026c31198d71135066e0cd8215818a013a0cdc0c50002066c3ef86970c0a123c39797d500ed066e06280010a72046c0cd82150c0a21d422594c1007644fc40b84610efe00ecaaa92c900ae106432b42158ea62184a60848f1026222cbb588c8833714e4117857510ea123c4604101833604040cd88d9001e066c25d82c520ca110c2ab82210dee14dc2b485af268621ac8938215099908860cd87ee842b249c46982f48337505410a819b11bd086eb0e84090ca90856b128787224e1e243b685392ce208544918925253608c42be869908861154b0e8de7098e1acc36b87730f3d08562ab96250f12602c94d823b0cd5082e22197768137124c24a849b07fe026c44c42098f1a1c3460b88aa83d307a42b389ff035606b44fd41f780f2006446f408180f21d9c04088f482f3549444e4123986206ea08bc65d006e02843c491cf02461e1c901837b21d2053c936821904a61da40bc81170361064e48d87d481f307cc4bc821080ab305c35a4047844201541ef8047056a0aa40fb82bb00fa4aec8cb8557088617442e9842f22124e841c699bd285e064c0c383f30732304a02ac0472bda0aa402a86bb07be08848cb956b08861e043c288110606155c2e885d30cce10bc33491090ee22364c8084e280ab0e8402a8728811b050c0a788c880db03140024047840a0834104806d07be03e40628005011a011c105877100aa0fa41ee91e50b9248442d288d90fc60bd432e88e084170b14023808d00a90586105878e80ab03140808004808f02342ce8209041a081407c83df057601f40248047289e11cc38286bb0ee211940708c74808f01541628209041a081407c808d0b3a16b42d286bb0ee211c4023405580fa0824106820501f20124046859d088605842d2906500a9082e13286d680ab19a432c80c5000a1aec3b888d90fbe10bc01f805482c30aec2ce919900fa0824106820501f2012404683df289e1c1435d877108ca03841268bf2811b01b41ef8205011a01f4104820d01f203140028161009208544d88045041602548d987e2842b0aec2ce91990b2e082415a82a905620af42d6842f071a145c51288af01be1f8c22983fb1f1d0586102820900da0544022809501be08d43f1408d840a03140028209041a03e4162808d02c2194c3864161811a0314002859d02c1066ec058726811b08141ef806d018a16742cb8209041a03e415882bd00fa01240cd808d042a19a42d6842f0516086c1fd89013372091419f84e284371cdc4b09299185a13ac06785172c3622ba10ac06d0412066c4d8807d041a081407c804907be082c21891b30e6e4b7a105c3df00fa0824106820501f20124a2780c5000a167415a82a90a520e3410588cd0f1e54fc455420b80fa038445e9251038f099c5a0416d80fa0124a2786bd0e1a1b9c39380e102d9066e10283df056a0aa415882bd008a556a024c0490ecd058629c820900da510c5a189b11139011e1ef840520ca1f7c102820900da175c32c866911b200642ed970f000a1a5c023809503e210bc07280dd138253f42a6414b8f121e143b691bb027b50fcaaa412f8bb61402058c06b061a02c400c80c68163013c03588f5018e000431e865f02d202c4183412384a20854139410193821f7a053d5bb0001013e063806b014e) (ReplayFast.packedGroup 6 0x19a403c8005004e007c00c88ef02861e649f583830aae446c16a86168033009c00f80290006003c01783df082617ac334956100f200141cb804719c224344b38019071622bc2c993eb12d65b6200fc029000600bcb428079003e189a013c0290006003c01784170a5217ac02286692d0a004c03c80052886054446786e711821c9c24d815b0ea6028c084959b0f0e1bc422192031e46185cbf2856b0aee045401388a28053003c01784ed082e1504001802f2d0a004c03c8005011600a43ef872711820ce4c7a98088053003c01780030bd6104c334801300f20014023802912ce206c4b9402f801e0f7c001968500260edc03c800500a613b40248465005e1d9c3b8878d04120e0c837944d1bba45ec61c4049801e01f4024800f07be01f425d80e100a613b400783df000619a400983b708ca139c63a4053800601e4002800f07be01f433480530976513c3c7870501c2048a029c00f00fa0126024802f805e000c03c89c1000900be00783df000619a4b4288e300a61b9c3ef944f005e189a029c0032d0a003c47183df00fa19a400983b70fbe014c02483e3084a05b2029c0032d0a1f7c03c8005001e238c0a8863100065a1400788e300260e5403c80050af6089c63888ff02261d4a014c00300f200143c1956a803f0e5c3734019800601e4002808d03a61cba009c013000600642f580632c6e007c9ee401380065a1435e8029111e004c35d402980065a1435e8079000a1ad401f8019082619942f5810d19c222743b1993702920df43c493eb0ffe155c30b86f1241500660148003196a00640018079000a14a42a080b100fa5aac024846b0a1a119c281805308962d0c02a807711f609c44554055800619a4b55846100de0f5403c800513624c2c088814124d644cca9786c9022a1c7c3c24053803202c403e80490006238c2b99685005f000c03c8653000900660018079003200a42078053005e233c48f80fd0cd232d429f8ac5032a1c9c37380c70cbe1c94b55887b160d014e207800300f200142ee8571196a03f429f877104121e3a017c4bb000601e40028669196a0f4c29f80c7019201f402280472bda49ac0708595039226540eb4029800601e400286bb119a314c35a4019ad0a000a009c6330005003e1868003800649540078003002623d400c800120ca155c94d998d0ca1006600980290032223c00788f50ece180c00140198026003c00c8dab0db500a600987290826004c00c86db001e163c2ef800328aa14cc08d888f079a50cc22a845d193e48d42cf83f711de050c0bb840c8033004c00780030e520064000803700520f34c72888e8053003c00c8001006e004c394811b0162163c2ef800300a60ebc22a845d0f321dcc4778143013e273c3c3401980261ca400788f50b1e177c001807d058a4194024845508ba155c3cc87730cc223bc5d39548801f004c00780050bbe163c0018081049e128c0028013001e02042c7800300a6006415084b5025100660098005001e1ca40018081018a000436d853311de05dc25095cb2226223a007d2550007000c0078019000a07dc0b480c50fbe0194000818d0116200c37388c1158a1af429999108033003c0018013013a031c03e83df0fbe006438680e118621c9a00cc7df0116254c46086e700b25522007c00f000600a401783df011600643339525012a55ac3c0882b012e026c02a86d70cc206ea04dc8d90cc21fba04bc79f0cc223ea02ac33900a902560458413086255ac3c39203012a1c1444c81bb0706050c5cc92512c562aaa04ac413086214a40458195012a025c0bb90d3028636dc1664097aa4a139c1ed86ba812b05e4a92846509ce13f2017c029001e000c00c802f012e0f7c04a86b30ee21e3c3c682090cc2026a04ac3df012e00bc03e80190026038404d809511b21e7c31e8c170dad0256017809707be01f400980e10a52006404e8047015e4e840648095044e08a492f808f2afa091c1fe4095808a5accb578095116a62bc07640c9808a5aac03795ed110616d436798c5183502be057808f2ad6175c3c485572f9902be2ed807d00260384c5582f31532110c899887b07da058464587250cd5026e8378157184a377421f925f023e2a6204bc02f00320f7c04b86b30ee21e340c386a0812f10c41f7807d007e004c07083e3025e236203dc7370fc61392017c019008a00bcb5595ed0b62306c217914b219e12a4ba584ca805f10bc1ef86592ad61e04017919700f6110c24984ad127626340ca809708ca31cc27a8af6812f1b5c83c878e80f755ac3c28811008a0274b7391970606110c2ab84e502d62694236807b0b8e4e848da895a80f701145cb8a25048e023c06e92a68053003c0018019007e1044253853f12a600a4b739197121e110c19784cb13ae4ecc8fe402f8d761ad461888cc805314fc20883df0862010c32c84a723d2011404e96ab2bda119c2ca85b10b4a306c014802f285e037c08c402f813a1bc4b0d8247071600bc1ff8c4b0bb24784064402f805e2402014c4110a7e129c8f48839254e0a7c45080dd0052216a036c65d025d003e007800280d75c7c03b400f801e006600280c5000200ec03680b100d614640578019026206543cf8533266605dc47683d315f210bc31e865f15f501b600280c5000205a40c6808b00da1c1446c8077100612843d186ba80db))))) (q (q (q (ReplayFast.packedGroup 6 0x79401796710af215f400780010aae105401c823108aa05cc78f8d4f1a96117c03392351e4105ce001800503a612ec00780392ce215f420a857917d20304000811b03ca085c017929b07b2155c0cd81732e32350422f84990dca044412196af1411066e21796710b7a16e402181d30462030429c856d03361b0c4ee403980060014b38857d082a074c25d857917d2030429c800f0002079410b8039005e0f642a0894522d656c42dc85bd181627720f2c02f25363ba4002800303a6030494d802f0a72003c000811b2ce215e477284bb0afa0f6420a83830cc21bdc5f481e5085e1b620f2c00f148647d463141d3805e4a6c1ec81d303ca472c77041e583a600bc060800f000259c42ab821703ca495408d81f702b23c520fbc0390faa1f5c3dc972683cb074c01796710af20f648e58f1083a759c42bc929b0182003c0008557006e074c1189255209e37a46f582170236075ca9c80a51aa218da0ebc7892e521e120e9c00307b24a6c00781d72bc600048f68785237600dcb3880c10aae49540e992c92089075e00780012ce2155c0f5929b0182495482881d3823626b2060c3d90006075c007800103a60304b3885572536578c7648ecf0072085c02f91012065075e00180c1001e00040e98ed72ce2155c94d85791d92019c76a41d38006074cb3883d9253615e47f881d72bc64e6c80a41d7ace215e40e9929b1fe2085c01b8557227640a20e9c0372ce2155c8f681eb0f124a6c0e997331fe5074e00183d9253647b43c0881900fa578c333817303ae36347f5968903a63fba0ebd67123da1e2401b8dde83a7079424c41bd800a16220cdc003000a10541fa9318832b446c33285eb066a185a0c6cb0f162e1d4458a4187814a25ec1af4181a612025604a878682f316040bc87510e8a1d7c635417982f21d343ac8cc482f3319c39f8c68819351cc064416d800602e4106831482d3001427f41678a7a658a0b0c003000a105429f84a70981055e56196f11b7e2afa098ced12f6e3b32094cf071d7a3b3c0bb8128825f000c6998d3f1a5a5edc69d412b9dd639b477797b71dd9033e067980e825304a475e409b89da3b340bb852f013504a67678f05292a3be2091d06128963c2a090d03d1fd214d482140fb81f6000a08fc2ab2849045e00287390dca24ca089c0030966062c1b7812b04c504465e3811119221d0c64641118e7a1d3c64741099516298c08487590ea23182084ca6318c61d7c65f4101806e2562070c9cd151d03769b8966f061e19c4a8040c980060aac15b8185084d031e149836a818b278c18883130616301a061c33f01e102c63789964815f402c84b908928aa3bfa051c11b0a7a150451c409b9dfa631c77c40999dae3b6423b8ec8812f000c0c5993525e21674ba0408984da022498440958236273a046c003096601340c5841f0a4e115c1b796f2803b007403cc44500050076001801d04b612cc0c5841f00f2042c09f95e1176501e60028003003a12cc0c5841f0c96149a00ec0030316107c05e802131a60304b7a80790fe609740458255048a10ac217801c811757840014081941e27e40d38a0680f3001400184b311aa062c20f853f2c1a1e9ca6e88810c9617c4b7a82c90a8501beb69800280cb21b414e98451ff5014e01b82f526a9009e27684bb008e009c02940638e2a016633486e880a700ec29f8077094e5b9c38a956b232e60443c4878108861ddc40d876d21d64a640a0805300ab14fc65a405380a6405c80098932d49014e31597ff1ff1011e0098047000600bc029844300aa05ac08c86f10186000401d83bb1dae4a9476a4055a32e3b2a029c00311ba1764a17832f25321bc48008ecb0c6e050401f83548093001434184a4808f00140018077083e004c17f8133008d00a60148002808f0bb417f8003008e03041224047800a14fc2c38b76802700140018421002600643f584a7004e1e9c29f800f03ca17642f891e90002030468f8ed527ea3b3ca498ec923ee20e494c8ecb02821bcc9068ed8804f001403b956b0f0a46ec3c0881921d61e243b683bb001e000429f803f0fd64fd48cb8443253205040139767202a623cb524027800a000c1dd853f232e110c0078001333a155c1d586f127ea55ac3c291bb0f4e17640f2803f0fd652cc8f086610e3240647fa829f004d007e221832e8033000c210801f013a00fc03b80c3000255ac3c487810f0a1ef43b690eb2376204402390232e623fbc8cb999d0886155c024816b003250d2024c003013a39b412292610a89011e0018d9d1b360762017c0c10005007e00180c11da5004e001801301823b42009c0030026007c014c0c30001007e001901d013a52ccab58fed0f0a4aec8cb91bb0aae110c00f816f0532009c2229010804f4e0cbd39002803f000c04e807d203a4aec2ab956b0f0a20448dd878121d61e243b694b31fda00fc03b842100324984a1a85451ff500660028051048a2c9414c822503aa23c40784013813a01dc0078001333a155c14080030cca17ac0078001333a155c30b86f12236465c221803f084255ac3c487810eda43ac9cb8fed00a208e47fd83190a8a0a1c7ca400f8186000a002c0990007000c03c8005001e00bc01480130ae61c144a989c10e51004e0148003005e5a140098079000a006404587f30dce510c36d40198006003c01783df0bd6) (q (ReplayFast.packedGroup 6 0x66c122813300ab28145bd8b7905064f9424182e9170100ce253853f07ae0e6c01c84bb09da3b2c68f8ecd008e004c4a88ed7285e0e5c76c865f049a18341be823c805b0e6cbd1838b036a4a6200dc1df094e14fc1eb801b00660aac15982b705760c2c1d9823128e5006e0ef84a70a7e0f5c1cd80390716088c1ed86e5003600b4a1781190d4e03ac06c80e908a601541758b1d048a2dcc69486370d1a5cdc05b82511db501564a88d2905da346a016c4a70a7e0f6c01686948037077c00d80290a7e00e40168055163900b61cd84a70a7e0f6c372802c80ab12ec2768245008e046c17d403383be14fc040821d054250bc08c919900aa091401942a183be006c1c582eb054213840da41ad941e281c0d689ea836b129c29f83d707360d540da895104fe29b469442a18a7e0e6c8ba860d0709087692f9109285d020600d81df0a7e00e4014838b097613b458e821d048a011c08d80811412281c05c842d140609ac508421d85520a9400d81df094e14fc1eb839b00520e2c0cd827d12a20154a178397041e0b34306800f0392172c1c241c98b9e2d2c04c811b115e281a00dc1df0a7e00a410e838f05064f9435482a505520a9c16d801b2332564ca178675039202dcb0683cb04c5072629f828323324a6406d942f2b260e6c253819b06d6132c024c2cd0c1a07b200dc4a70a7e0e6c11180b7000a154c0e4801b005b09f41b9401b8a7e129c002801b005a0f5c02492a7058a15fc1894283831e041c111421d83be14fc2538067000a015403c80498736154c14184a70a7e0f5c0cd821d009217d415086df01be50ba0efc02907de00e49518b1d07da077a1f7cebf05da3bba169c2e127c9077e1698eca81674a8c0b780390a7200a41f68eeb06f63c0c0ef838b0cbe02ca1f6c3a32956126c75c43eba95600a209dc18b027508ae15482a704bd0096012910c836b06d41aa407d9976183a022c07d04550006022800080d301a4000424b82a2092a1ccc3f907310fa61a1882c810b14ac04241dfa546077a1cec66907390e5629f839487cb019c27442c584120b121f1d6b303f9037636180dc8767066c29142418a7e150a09cc3630271055e1208156875b01d44eb40c985660322062c6f10189023e04783b2801f003c1d6438f83360e3a1a7c20914e9044e0899176860b0c141a741c189aa07020f3c20903cd0f86104927e87bf01d4a8343dd841219321edc19b0a390f660cd85268083003c020437183360dc21ebc19b23d10f560cd91ea87a3091c6f243cb894e09f40cd916c82e7019c0b983ca863300e418c43cf801e000401d802f00ea012ca6088170efe4b2476f83cd87a60d821e4ced5146a3b221e2cebb1d9a051c5db403387a6019c03a83c909c2135c13888a10b6216940f680d901d2154401943c392a2138a1dfc54f1b750eee02890e4877315043ec43b5943228b43a38a2a849753ac3c391270f02092cb4643b187f24e7c9e641dda71a03ea09fc07503b9029e00780a6825b08dc1e9825d041a04b41fc9741027d072e007802f0002072c1d880391df23c140258ece83970ec40178ecf00720ec40178ef91a620d4c0e5800f0002085ca59924f1e121ddc0ec87c917f90ec6c008028875f092405e42d5807647b48cb87810f0a20648dd96a483d705bc028892c83af094c29041d38566660203dc03700f503068f6912f02b101ee0eb98be807359c42bc929b0182003c000855703a600e401b815129d21e1c901811b297a26b482c800f000259c42ab803903a6030408d89ad006e53a43c3920302a252f494d81eb00f60b5482d407b801e0004b3885570072074c060811b135a00dca74878724060544a5e95bb2536412a002c00500f50b4600289da80070b4400143a1800a1bb217ec00505f906d60da8002825b000c002812c873f115c001404d809a000a05ac0b50005095612a8002873b00141da439b91ba000a1ccc0050a49035600280d4872f0f5c0014395800a13ca0eec1dd00050e3e00283f486e3001425f436b800a14221b2c54500050d8ec69800286bf00145f4435d800a2582099c00502650d56002861c86a734cc001434da382000a19cc00518150c6e0028c9c863337140014317951a000a18ac93700050c4e0028b1e83b3076400143119336000a187c8b100050c3600288a284230014108430b8c76000a0c4c18900050c1e1a6800285e7001494e42d5a19a000a166c00510c50b26002885e858b00148fb42a1800a216a14fc0050c710a4e0028854850f00141a9428191aa000a101c00504050416002810484fb20a40014271a2d6000a132d3e100050986002850e84bb64d4001425bb1a2000a12cd5fd0005094ea1d800284a30014bf1424fab2a000a123d6ef000508eeb768002846f4bc40014235ad8a000a118c0050c9508beaf18002845300143f14227800a1f1a112c0050f51088ea7b8002844300149c44215a1b2000a05ec0bd000501ce039800280e301c400142098842000a0fbc00507fd0796002872a80d301a40014033800a00ca0c5c18b000506460c88002830b0614001418f831e000a05bc0b7000502e605c8002817702ec001419b883e000a0b9c41b000501d620a800280cf01d4001403980060014007800103ca085c01796710af24a6c1ec80c1023600e403a99350b5608c412185510fc6280201cc003000a) (ReplayFast.packedGroup 6 0x9c276803b00be03e4016813f1d9226dc88680130eee202c76b413f8cd2018c3748ed91da21bc429b849b1f6d03e6029802700763b5402385e1027e00b4a598ec900be00ecbce87770106400c10980f8827f155c96a86611db103e608a803b01f2205443693371db103e610583a480cb084c08a978a808f13b40238ed080a7009c021c08b0059009e09f8043085a009cab5878910da199c1ef8053203e4074810945100ca3fb2021c271006b465c013956b0f0a46ec3c0881909da00ec2258013203e5ffc1e99010800300e40da802f005203e414080011b1e009c68f400181f20a040da84a7008600040148271005e00e41e981d3044602dc1138035038e077c01680510daa3494a598d4083bf00d408d981130021ddc96480511b59071e6958dc31afe4b240a1942c81f300e4000802f00520a9415993e500861a1433b82af0d161cd4367838d0fb2071c6a5969b2ae100060148043036a0abc29f82a505660e3433b86cf04fe0a1403a81df1b4a03e426f84db0001077e01c81b5055e14fc3428735038e00ec15282b327ca0e3433b86cf32ea046c0ef81bb2666378c215824e83bf10ac1da41c7854a0acc9f282af071a19dc36780431b1e374408d8383144228743a18a1e836b00e4c9f81b5028200bc01481c703be08646958dc71b1e440c1c18dd084330a9415993e52336288c08d8d1e83bf071c152802905664f9401781b5028200e4c9f842b03be466c6c782190439077e15282b327ca077c68f821d823628c20e3c029005e00e40e383d3043a010c138421d807200bc01481c7054a0ac415993e5050a64fc13f80f3002a0abc34580750856093c12e9975023a140c05e804d0c8a097a0e3c2a505664f94142993f04fe03cc02881c7089634ac6c795bb1b8508660ef919b1b8e14e46c741df9a6e14e468f41c79a6e36bc1d48d96836b00e4c9f82a5056609fc142800181e203d49f280008367198492941af9fd63fa47f697b71fdd0696112832083475394026418ba0465edc80a417d8936051c1f5416d8686054ea94812f874202d2096c10702570ba49f2412980ea0d82093c6490b9903fe07f81a513fa069c51340ff822a06940d781a315f103ae014802f0cc2197476c938301d1036606c872081d340b403c901881cb4b3480240dd917a03740e38c3c81bb09a41358b2c81b32f043b087551881026e59a8759169d0216216842b0fb10176014805d0706026c04280c98076251204dc05d013600e4062c3831e05026e04d802900ea0f3202ec05d018a025e1e9824e80bb026c04b8029023600e40978085072600ec22583cf298244fc028880d1026205c35f92030efe06dc0dc95552006493c0b880ff0282015c02e81291e0e34bc6988219019a4c2c24a817d08c613e4128938d0fda1fc434785e6810b025c014811b00723bf40428ef9078a274c22180e8818b026c04b8029023600e40628473316e24eca268fbb019210ac518844b010a03a41e240c9813600a408d80391432288c018844b30ca0f1404240c593aa65d404d8029007204bc03a83d300f209741b08f010b3a02140a08153078a3bac0b680c9062e09349b580c5018d026e014811b012e00e47878efb00764ccc78283d3049e026c06c842f205630ec08382d281b3026c014809700723bec69a8d391e1e00ec9998f0500f23c4c1e9824f08c2016c75f825d0b2a046c09780d901ba05040dc87ad0f5e203c8dd8835249e124410986c92fb103767898d3700520374072803100aa231c05c862881cb01d450c90cf087a231206cc24f13aa3c4c12e8d37005201d40ae816d01ba0324314824d018b0b4c5ea409b87063c5202dc11b02ee5ff44258851237620d43da9555249e37ec24881b72fc2016c02e8219089e0de499c408580723bf477d8029010a3aec04d80d900f210247804085810a110c01c8efd1df600a408d80e900f23c04062840901c903a677e8efb1df25a24a57881f1dba480cb6a9609025503961e98237049e05c4230828e81b3046c01c809b02ee0f4c1478461049d031605c80391dfa00a406680c50f562064b44812d1df1031601c8029297a3c0a042c0391dfa3bec04b8029023601d44e98ef900ce4cec04288451d761ed4066960903663bac0b883d300f2057405e816d04b902ce12f80bc812f14e42998f0e805b00a400d825b003600b401c84b303160f5400e819b243e032412a830f085e10ac5d9838b012e0a9c8fe867522f21b3c0f98ed91e2a22941d18f0281032844503826d140100ce2e9842d0b9d00b600d818b243e583200dc029007200b4951801b0066046c04080c501660fb47808eeb1d7622ec3d691ff12820c741a740c5823600e40b792a31d7e3bbc77d837b117600ec3d791bb25923c141e989f300aa2a6a040c02d006614e429e8f14806700e47688ecb00ee3b3409386fb1db1006e01c802d02de4a8c00d803313de046c76880771d9a189424d844b2a7a2a4c23f8489152a312454b4033805a00e40b792a300360154019816f25463b4476580771d9a112c0938a9301ca031202ac03105a500ce1c588af152100b600d84a7005214fc1cd83d7005a00cc08d805501be5e8c0408951048a2812040cd290b8a0dec50b4055805200cc08d839b0a7e006c0cd942f044a0364040860d00a9020600d80290066046c29f808081b30be486d960c8103))) (q (ReplayFast.packedGroup 6 0x170406e40b18072018402083f90002077c276802b2a5a01b41c5802f0856189401a80810d9e61540a080a50f0a46ec06e821301c64b34392901681030aa4173820f0ba101b6452802f0002077c8168039201e3b64ab587890eda18aa030c01900561b04000800f0b7e185c4a896e2806b00e40138ecc803300ac00c80b100520e2c007802f000201d438786c1236a44242e585b303b20aac1538cb50b7e074c13182f3045618341bf81c900c213841d88473060e00d41be89570e922e4a01ac0390a7a00d47fb406180ea000436080b1005e003c2d981d305e61c3c95f895109c90066058800f005e0004387801907f201b430a802b0d8216cc03092be80db00641fc80b1001e18642df802a803302c4000870f009a01b4270808100561b048848019076102060368141016200bc026860d114a003c014838b00720db4016802b236a4e842e583010102121408d919b201d01b6015804d0c1a01d4166838b01622d2c03640b1819214fc268827d09be1c3c03a804d059a17b4015910905520a9c1738bb3016208dc21596b08193134413e84df0456615401540b1855a034408f406d914a4dbca7a861909ca01b4536827f2ca20ab44a8406d84664532015c02b00ea00041ef802f289e077c1c580b107f217b403684db059a183426f85d7176a1b2c127846913aa1aa41168c4f03c603ba036c02b07be00bca27838b016200040ef8003008200e425d81f3037601b4033824f13aa0324305823f03ca175a064c02b097600e4020802f0002077ca2783df00060e2c05881f3037601b412782470bda17bc03a95b30c3e09642b0988701fa039cbd183e880db0e2c0f988a50bda17dc5da806d0af6182c1bd840b171e2e445b78b930d2251d43698700816300040ef8003008200e403a8293009a07cc30b84d3099e06ec2bb856b2ace0f940368d4f28aa0f42015c42b07160f4c0208039005e00ac08488a501623c0c01680c91db102c601b8351211a6364807402b8162000401781d30716077c1e980750e1200ac39981c7010a0ab40da82f280571c240588001005e074c0ef83d3008201d415b82b905e6182430685cf04260514cc2837532ee02f4016816100ae09040a0802a828b0e2c01c8085114a05140dd847300da0dec5c98b8b09e22e220efc27d2ac607620e9c67b0d0e17b42b580613019071e1c587090e6602141e98041000201d405881c7036b182430681b50b9d071e1cd82f303ee0afc33e84d527ca55c20dac8a5005e0e2c0208039028a06ec036837b248905160b083ad2c1a10dc349838481631b142d480b100ea000402083d3044207642d182bb05524f94215813f0c1a25441c2413f88560fe400083c2816316a42db86870d0217b42ca85930736185c398839b00ea00e4020804d021a0a4c1c5846d09b200bc3ec81bb114a01b4058814f028a3b1a058c4fb01722982036ced9201e40b409f901880c35e5411f4019855632d42394013813a004c0058028802702c425d800100ea367400c902300c201dc009902500da013425584a9036a250c9348fee836b12ec03a80b10032408c0308013204a01dc01f8c0280db00fc1fc96e70e2a300a030cd9d095a0c4408698a92dce409473681bb0716197c1be839880333674058800100ea01b4030801880db3674058803f000201d4812865d2e1e176c7f792d50052155c8f6919723c201b43c084430de20fe4249907920260f4c177825d04e24afc2d681bb06721adc0bc829b071502c625d853f037606d481186610162004c812970f0bb63fbcc1480290df20bc48f640b18a7e06ec0da90230cc200fc04e8075021a17640148099016247820dac53f036a40941888018836b14fc0dd824d036a3fbc0e380631cd9071e29f8d9d007e000403a981301fa01da0dac24d02f60102035d56b0f1221b432e97810de2176c8cb84430f020e4ca25806a827f102416a4131820604aa07cd235009902668cb802680a755ac4e098430f01009e0058ed3004e3b3c02f80531dae026476a80f92776206c41087c90efe04c48198ec88263018c3158eca81f3009c767800b1da600e4098409980163b4c0138ecf007204c40298ed7004e3b3cb878ec90bb617dc0058ed30806017c23283bd097201dc22180512e3e50a40af80cd064e03d2029c0531daa002c76980271d9e00e42f097371d92100c02f846502620ef425c807708865b540fd4053804e3b3c691800b1da6000401c81d90261009e68e800b1da634841c9807907a63b5c12e84090bca09342c680271daa197483d93152d4621cc43c849f093a26643e487db2f2243fca93922b0aba15643fc8304804f01e41e986691dae002c7698bc51da2009c04c87150dd1009e7658ed71da601d419c8ed90716456a005c4ed0076009c29f800b2ad61e243c08785239e20648dd9399232e6674221855700a64044bff901f003a004a029c53f204210ac217852900ea019c12e824f0cb6142c28180bd009a0924322901f0cbe05ec1fe8c8b04e646c413a8fed04263fec3a08b25067e3222005c027085614fc21785291da200b40218ed90896530403b8813102e126c41b91270efe131400586f11daa014c1278ecf221a1ba476440538a521184285848b0d920442023c30904f9009e029802701f23b3c1e9822f196a3b5c76a8047005a112ca6083c9053a205207cc05300ee) (q (ReplayFast.packedGroup 6 0x44007800100ea000c14c805100da0d4c7849435102a205c1c8877f1e16555497c80570ede04bc1a4406d8052046c01d8977200501ae475956a80c701d4033812f048e003c001800100aa01e41e9824f04ba01842ca83472c3610f40d14055848e000403a839b0a7e0cbc18d854f00a90106008800f0006000403a80410736129c29f832f07ae0c6c2a785f1072a01561e9825c8083000c0178039005201047e18ebb1f8247b4a2a87891f7a21b443b876d00f2086c7e24041805e00e4014800302863bf477f8177094214ccae58ef9018a00c608d802f007206dc3d991cf245601e47804011801e01dc00c80108037251c8074019805200bc01a80390c4a000c08c800b201e1bc44a3900a802300a401780350072189400180192012402c2f080a1094220943c48781200a1db403c900d0022512a00cc029005e00d4001956b0f0a20443c08819007218949cb8013286a3fc4b4480251fd601e47f9400f800600bc01c80290032006c55a800f0c4a00d403b90f10142052400587811cda2064b4480251ff200ae03c9000801f01d40998029115e0104018800f00aa0e1c0c8802a806301d409980290082003c02a803111ca00aa007cb8b034206ac567800f140d010621588e88037010403a801b0592000c0998a6f2ece018c53c84eb2562000c38c401b8052006403a813314de006c01c84430082465c8c74063885e0e2c53d8a7104da03aa020c38b115e29c200dc02f006a046c4f58a7300aa003c2158a71149a069c53c401980ea04cc017800100720ab415482a70032129c08c801b25321bc41128443058a097c020919731fa29bc535824d122d0106017801b007200a4001800b21e24034219900a80330e2c00c402b805628144fc8475141d00ae0ce81ab15a90066020829705ba0a5415682a905560a9c8e38019023e000c01c802b00c601ac0f4842f08566052035c02f005200d403b81490cce297a031c2a705520aac017807504be045c11b847300b607a456d806c80b710bc21580dc80570aa415582a7023e01d4736802b04be045c11b847315b610bc21582d88057000c31b8075026600ac33088a48083006408f82a705520ab41558075026600bc0008039005203b40788a6d017a110c22d845326d639b412f923503ee133c0f48a77013243c200cc11f054e0aa415580750266000c01486a9242e0b6c1748a6d0c6e39b4020802b04be045c11b80bd316e008400a8adb320610bc00c40418cc2010410b826d16de06645c74041962a0b2c585402b8056199c5c6402b8cce29ec56c8b7f033e0492012c06b0025006626d83e8801f040c9f240038cd2003c1388029005600e4001801901523c0c000806303be0f4c7748f21004a3c32007c02b0072000c0548f031a9e352476c8d4d000201d4294853f037610ac014803b128a093c23081df1e42016c07e8ec6800700ac00c80a90e2a00a401a853d00064e84020800f01c20a34c84400f8856003a020c00301c610ac0644003803202a40158029006a14f408d871500062c8c16980e3085628f451c874f1475000e00c8715021207cc29f80a5000500ae01580b1001f04fc02080190e2a038ca278075014a0ce40f993a10052003c9f2925f2af9003e12786c1001e000403a80190e2a0a9c366822b028a02f4010984b05fa0d1426e84d308824f340264145854e513c03a80190e2a065cb63810d0c160202090c1210d9d04fe020824f00321c54071944f00ea029419c81f300520aac15d86cf00c6048602283e28083513c0528075008211cca26807128e602f2020c02900321c54071944f00ea029419c81f3025a1b1c9d0825d0082073a071c00103be038a073c46f049d038e0719943289e01d400c871506720442071d44f00321c5430b861f078e0fe4cbb962b316a0442058c0190daa006438a842b06a262a40158029007201d4052833900c602c4591989d00c203244038019065a58ac07640c980321c542df82e324be5b8a058c1f301c2172c0e8821702410186591835911ca02f2020c00100322544abe402b805200ac020801900c255ac3c291bb014a018cbcb905a814b00040ef4061800200e46ea81d921410106015803900321c54807902d2dae0f1a015c02b00321c5401c900f075606ec1c98da70bca0934000956b237a1e243c08ff50eda512c11c89550b0a549c03b861b279a0bacb3c8165087500ae2f2824d00320184020802b0daa06ea030c001007201d400c9679088603f48cb8dd48083000401c80750032362c7e38169237a3eb2015c029006e17948ce401980320004052802b0d8200040178019016201044d085770b4e559c367825d009a0aac23989510761010600080b100820064ad980c903c207540688061115e0e2c08d8a1881a3041435440c9803215ec30b85ed00564e8436081df127e1744028895106ba03cc096824e816300ac36080190b7e04fc30b4061805e0004030801900da029629f839b094e50bc1eb895080db00e480480131da5018600c800100561b040308e3100990186020800103be13b4015952d274201b401c801907f20184124822b28e61b3c92f985527ca15dc0a0802f0c4a00d44d0958b014a084c2e58789239e09bc139874b01c50186020806100564e8400c802f085602c4127825d046e10fc09685a70b6a562c4d040b180c20e2c015842b0162) (ReplayFast.packedGroup 6 0x2d52058c42b24a202be620873d1885016e217842b014a02bc36786a50ba2016c106825e80b7029402d40af8456016a054c21106e21cca052c2e30719027e33285eb061a0f742a4911a81332ae44ee4091805e0912037c0031b6101b6001806b0a8239b480486fb08963154cc88c4480d714dc001853d0a62406a031c0030072227c457837d1ff60186225809880ab000c01c800b006a189403b90072a360bdc04840418072002c8064031800619bc33c8716804b65cc5e9401b855a241a009c01301c21d643a68cc280270384632873f18c5001e39f8c3a800b0cdc1c54003800a05ac0098029004a00140a08075115e046c001919b2a5e110c3c287872376480caaa94bd243606c402b81bb02e20e6ca1780bd2c1a0894cd34003802600bc016801b002600a408d802f005a00941c588af000a050400181b90f5a1ebc3ce91bb2aaa001c02080311e2e057ca118ec28083004c00281410376057ca118ec6806319840d98c09085a239a012c00502d6004c0148025000a050401c8003005e3bfc08d8039005a3bac7818efd02ce1be43d987ab108e206467196891e0201e477c4025802600a400281410072000c01293090f0e480ca5e909e804b00140b5802923da1e1c9018785237600dc0098005028200e401292c9297a4232012c02923da1e1c9018789239e00140a08013005252f408d803900f222bc850865d0699004e002815f002600e40178029006a000c80591ed0f0a46ec3c088190c4a00140a08077004a401402f9689259a4e4c80482131fd20e6c253853f02d617647fb803104d25fda018c051005247b43c4886d000617fc8f085570de222849534025802600e40178029006a000c80591ed0f1221b40028079201a403cc22816b1fed004e0188077005200ec002814100ea000c0098067004a00bc01a809f0f121e043b690eb02d60d9431b402580520094015c02f006900960098025000a0504014803b013e1e0487587890eda019c018807700ea05ac1b2802a802700a401d80050282000c017816b006a027c0098781103201040128055202e3fe4333838b01d209141be843480ab2064b448028808300a40019689202900c60af8004803f165412e401b8a7a14cc0dd401982866134c04400f80420054038990327ca03ba002c03900ea00a4007810d0bb200140c4942920de0bac05b8019006e007c00d8dd5077602844ce9042803f00a401b942905d601d408685d9007236441dd80a1133a3fa200dc029023600648378171070600a429e858b23d9006683780b702e20624037802f007200a400180351dfe34b477e8f0302360eec29983831dba00c4a5781ca8023006c8054005800600140078039005206248378011085e10acb4d96d51eca006404787130262605200cd4292a663d92008c00f000a5a6ccb54005801e00bc014803502360624a148011300a0cac19181ad32d641bc05b8075021a12b40008029014a00142a9831a802341bc0c280b9031200bc01480350236000c217842b00220b4c34980dc80235c441218a08801f00bc0148003001e090c122829900a2006401a804100760044030801f00aa0e5475e93331d81004601780290cf60d4c00893331a7d0186014802f0032010401d8393006a046c001800f048601441228299003e01541ca806300c21784406881702461dfc8018f0680c700bc0148035000602c49998f0880c300a401d805105320e941d384430aae5cf4c1880d11649010601780190006003c122824300723aec01c802f1a5a014414c801f0082015477c4041805200d401c8003076e017c1ca98851df9006601491ed000600bc0078243048a018c014803700721e148dd80191b224b2418c4019805e000c0078243048a0a6401480370f0a46ec0358061192a03b40208019042615bc49f40198f0a46ec0358003005e003c1228243053200a401b806101da01d40978c9501961e248e7806300a22f8c00092cd00da136c26a804d077e02a49278018815300bc01c802900063e4c0b980af200a0304846406d80ea04641a2837711ca0ebc137404180ea04bc001802f001e09141218be3053200040204061805e000c007824300a200a403680a500c207540684061805e000c007824300a209145f18299000201d40f891c3038a04bc020c0110ede0c6c1a2804100c1029615f82ad27c901b608a802f0006003c121802903b648c4114406b800600bc0078243048a00a40288be30532000403a82c92e7a60c407a810501a24f9449f82ad301d018e0288299232e55ac22187852e7a60c407a881101a20c0c2ab893e80ab0f4c02a8f93049d007e97c805117c60a6400080750ede007c02082c92e7a60c4c0780d103e10106000845b099e03e200fc00100ea0c6c27540118002129c29f83d71071003e031801f0022003c0178039008201ac539842b14f214f42998f03005e02c4014806d29663ba2035c01f002200bc0208a73085629e429e8f0c808300a400f8011001e00e401b93090f0a1e1c8dd920302364b24a5e81cb211a00a401b806b2095007e008800f00520104031801f028655ac3c291bb00764e5c964806b1f45007e0148063008200ec008800f005e046c05280a92666400c3bb880f016252cc1d2801f1dc502c600080031a863c5c253853f065e0e541c782c48153072c76f40a58052010401780630076)))) (q (q (ReplayFast.packedGroup 6 0x198c049c029003200bc01c8007042600d48f6878523760394046802900c300bc030408d800600a400c802f000e084c04680352706404200cc075000e019c049801900f2026619c82350151024e2da85cb04b902360038383012602342e580290706024c00b802f007203640d980b68127001c217842d187631043a885c7187d005e334802900ea005c003808d05ce170430f83c70472011415a85cb015202bc61e408d821210ac9288c410e9e30fa03ec24904dd005e03e8003002e00bc951816f0052001c0318a9f154a1d443aa8aa30b8e2a8203ec02f0052018c001842b002e00bc951821e802f000c03e8541002d01f60018017000e00e4014802f085604ec00e836f011a006417385b5189204b49d086cf04ba19d408591fd06c60aec0f58044802f000c00b802f04a9005e064800700ea005c08486670671005e2e585c704e1004e4be87310e6a04dc0108314800f00a400980070032005c0848075085a01f419c80a9056e0a9c0c893e50cd2031203ec6670211005e00180170a8210ac217850b04c20e7c06e4019817e05e2009c0190026024c04c842b338e12bc1fc852100fa2c8cb4f91fd07ba029204cc09300fa001c088409380fa0064003809306d201d4054827104c2190c2ea409380320e2c03a83690152004c049821508564414591828b2fb600a407683331e46034408d853d141d024e00c807506d202a48828039000e08c4be381f5000607ba03ec42d085e001c03e80cb15cd01f603a83690cce02a200cc013003201f4bd5828b000e19a41ac823703fa10ac04c806b14d209a44f0407d8032001c13e8665164e262c1e386650b52044200cc003005e00a4056800300fa0e2c0098093005200bc01c80b9003202ec03c90a481770edc05b4019800600dc8f687890f0a473c8dd96ad049208dc00c92c92145006601b801923da1e248e796ad049221b406082170cc243f42ab9333000608540118015004208dc8228fc90cce5da409c40b9800600dc80d80a10f0201e440c986680fb00a403e80b9006e02843c4886d01c2480481140b9800600bc056407d800600a4017807d015b017401a407d8026024c0148039006e01f40508785102202b4a60900a815b00dc056407d86ee00a4296999b022a040422180370032602c01c80790172199c03e40b99f9a36246c38fc329d61e144088101006e11249c2824b074d01f61c59865018e01f2052c359046d024e00197ab005e00e41c580070126198432f90c32052427478e90bd182e05447f0815d02ad024ebd58007012610bc216806b15cd024e00197ab000e15040358a688027004c21780928137054421140938026005c003842b0221005e05d851305a1004e8bd82e1000e004c00b809b014a0d9c05d837701721d5439f87511982024c10880a904fa2ee406881ab035102e605c8489180a09a465f40a586ce02ec21680a50197032c39f8751191d032e64687451921026e05c809b18fe2fe42168269195d026e05c809b17ee09a4151409b8e761d3c04d832514d1026e3a786b922f60b5c170801705860d9c05d80b907160bfc049829f18322fd413d81f9175e0c7c619821106ae595428d87dd13b2328200bc09b147a28ec39d874f141e28fc00b8a3881370d9c05d809b148a1d6c3a28a4314920296049829e81371d5439f87511482291c00b8a12802700bc1b380070132024c8bd82e105ae02ec1c4801b009a02a42f5818d2c56090c1088371192a033c58d40078006001c07180a50026026c92883830a820344282827c8137026c00380a50cce16fc06c409b800e0294009866701c6032c13e80e90136314407580d100d503ae07180a5000e004c33380cb01d211f404dc09b0462099c5fa8759180103a6333842b009a190c2e840cb8006004c1fc80cb04c21502065c007078e0294009866701c61884017807501364e840658c63171a303462c8243048a1a6c0e682c723860bfc05882890c921f740c18c5a81970f1c310802f00ea032c3ac8baf1952306412181cd1642470c3ee80b110ba192443f8caa8197000c1e38bbb2522090c17f8cb90e4630748e185910162192465e409b81362d1a062c0ff01a102c618a80930179004e05280e30026029421780c48027004c21580b119121d0464540a5800e00a417180a522f60994010801505c62c8c06540e3800e196400086c101c60f1c13e85eb0b4e0f744c583710739038e00380790cc200bc0148039016e038c8448eff2b76402a071c039005200bc33080b701c63c24a0a901481c700e4014802f0cc202dc07180d10315038e4cf802881c3198c01440b7800642948488f11111a407202dc021002a03d2003c00301c2001c217842b00b60a9c15a80290a8206440908067046e08d465d80b1005e00a401c80b70706002c02085e31fd1038602d82a724be0adc01493a102561b3c352958a800f016c003835906ce01d405e8015004200a415382b70197497c1698bb0800f016c153802900ea001c07080ca800f016c153802900ea001c00980e1867208d492f8021002a0adc9d0812b01e5001e216866900ea001c19c80d1070614f461d40d1800600bc0148039006a1894005951b0021016e03a80a50152016c064c0c9019719644f280e08193004c062c42d000f03146208007188503160628c7f0e9a3242062c7410a0d02de3ab826d0e96) (q (ReplayFast.packedGroup 6 0x1cc05e4019800e0cdc1b4910501e10056530833f0066014c7b04005801e000401c800d00520824003866504fa17ac88880b10042005403880730032001419f817f0b5616a402a82ce803300640e0990280331b0c160804506d22982007c039001a001c00d827d03820064006801b001e001c30a87110bd60cec6da8001003a015c1f08141000e03c426191b500b1015e13e81410412001c058963d0c920cf4c188554803b050402d401b801e00bc1214019801e00bc00686650485003e00680190036007402b8067001e446c2f585a707b9003e001800f0019019e0018209000e19941af4057800608240038085004a0d7c21782ce803b000c00d80190002003400386dd0e2e199488d801d026a58f42d585a907be0156294803300a62e340df8b6480a709b4456403396262c241358b0c803b446c13e80070dba1b0c2579180803700640a0800d000e19c435686af0d460d0400d8033003a25f2019c667004b00945c98bbf0eba2ef200dc1410412016c05a40198282003400383310032005c35680f105c2016c01d40198036001c198814100020034332827d223617ac38581e7220a03c421c9180802f000c007c20906be001a006c02900060064007800d0a820f7a006c003000e0064388870b001a005c034802f0072003c215842d003e01ac0198217035e0e0c02e805318a22c8cc4e80a280a7000c10b865f00a64102019c42d0856001c5a38b33169a593c3a18b488033000c0258039000e660c03a8017001a0d7c3518033003202141e9828b0b450066001800d002e003c02a8039000e660c00c807506be1a8c01980670096168c145805680cf019c01d805780d62cda01dc075007501560018039000e660c03a835f0d4600cc02580ab05560aa407385a28033000c03a80070856015a007c003002e0034003819b007201a40078019330602041e9805500af10bc0d285d680ab000c01c8007003202ac006801700d2003ccc1808100de0f4c017830700aa0e0c001800703360d7c357853d18760cdc02b40818006012c154819b000e168c0d2803280af0b840784019800e006430a800d002e01a438580010c12066c16684af0f890066006801700d2003c02b82e305ba001c388870b005e00e4115801f010210ac2d9801906fe14f4020800b08ee3fa200cc0030e16000401c833f00321554b4998308103000c33482e905ba0aa401c80070ba202042d1910f2d26030a00fc00107a6007c65a4057801a005c034800f0552015c0198669221e175c1e9820e80d3001c36286c1003600c404293da801f001c884800f005e090c02bc0071b6a184c30a80688097000c8b18006801f066c0078071056e0aec0c780b2801f000c01c819b000e012c0558057066e45ec65d80bd00de003a02bc007221200e4003804b002e003404298190006066c00381bd085e4f941c2404b800e012c303860900ae4424034c017001a016604285d680af001c0cd8337066245ec65d80bd27ca03b2025c001050e2d9a01dd17b197602f200bc003000e1b0c8bb86dd04c608d41578021002a005c34386730e2e17b40268b6700720cec19f81c101e90066388860d050e1a3200bc00704c60ad48bb823500ce168c36182af054e1b740cd800d002e1c44346833d050e0b3430396d1000d005e0018039000e660c31f8032801b001c006917704c608d415a82a7008a01a2006c01905ca0b9c1098017001a0ab41528085000e1c2c388866904e2007c01d804b0cbe043a025c02f0072001c378804b202e422cc3d8f0a809702140178029009600d41c18c3d029a310a025c0390052012cadd900c8097081c966403b80060ab41528085000e1c2c388866904e2007c0178039005200ec8288f1321264e14853401f8006007c1278ac70d1900ee33480850cbe2f22006c003005e00e4109803b0492012c006865f04e61f543c1899900ae4244ab58f1080af058c003400d800600bc01c80070de242f48288f1321261984006404b805e00a402580570cc2016401a91351fe50166017803930163c04773855f2e31015e01490291e3a0e0c89094ea809700bc01c865f00ae01641c182770faa1e0ca758ee500963bfa02cc02f006a05ec7f84057805e00e400386f10bb6015c01a862506b5015e32f80070de20e0c13b87d51332609a01dc003000e02ac00b801905ce021403a82e505520aac01d85b10fb20d7c33985a3049e047411b403b800600e400399830156021412e85cd085e47f451240198052005c003804505760af415882b503fe08141008075005e006401d8003000e02ac014804500ea081415d8225037a0c84042825d011e47f423c403b800e1c44334803b0c12442404290de807701d45b381f70d0e12bc0ee40198486183430a870b0e2207dc2aa938d0d1a12bc07d401785be0a2c0228028800f001c00b82df05160e2c014804500b2006400b800705be0ddc8bd80290652084c017827900ea00e43ea87d7017a1e0c4cc91bb00ae02348f3808300763bfa046c00323da178499b8efb0076020a00cc01705160e2c00382df22f600a40228329046e16ec10986590cc2197c374802f0032193c2da85b70221006685893831e39005e052802f011a00a401c80a9002e3bfc01d800704260064784805f270d005e0498383002d02a60498383011a14ec12b407d80fa0852052c08d0052) (ReplayFast.packedGroup 6 0x8e414c834b06820b340a940138006005400388af0532000401c807506ee03340ae97112daa0d2cc3796930e2207044e5804d030a004a00ac0050006001c457802f0072005404596d50376110c00c8de7232e425200cc00300b90056003802f002a005c00c8003000a00e484a80a7211900660028003007e505485480a10f0a46ec9648028802f000c00280390031005604b8003000a001c457802f0072005c12e804f00f2005400ccf031e2a05f476340158532014400a4017878200a40028003000e22bc14c8051005e00e403a8079002a3c0c1b08f14802b000c00280150f12005c85f83912181005e0029415213e0e4485040158006001401b8186801f000cc33901a801b00140019020800f00a400180050072403c0309020800b0014006809d000e018c01440078006003404e8007000a1c7403a8029071608948ae8015002e00643c487ff001e39b40aa83e705d6007404d815b02e2124c02696fd235500760028017002a003c1c5803900d9003e001801700321e1c893878523761e243de800d0052001c0028075044a4d5c8ae809d0de25fe449092150282003c07b8fe6802f000c00a80050052003400b8e6d2036053c04a9538802f000c00a8007000a01d438e82250e361a8c8b7838b151219a400b801d22ee02145da401d8006001c002871d0cd2005403a822522de00340148037013a09f488d898b047e163405087810f0e2064901801d1112404200ec003000a003404e800700ea08948ae9357001e00a429a9218802f000c0068015000e001403a871d044a1c6c351916f071619a403c83d322ee175c621844d0426407c83a90e902ea65ca00ac029001a027400a80170037000c01c800b200d005e00184ed00520034002823b0301005600184ed000e001403a871d044a1c6c351838b0052003404e86f1002e196432f801b0a7608ec6dc849304fa01343068015004a044c0b7401b800600643c487ff0052001c002871d0072003404e800b00823fdc3f997791309006600691ed0051005e0068029002e4514b0240178006001c00280750e3a089438d86a322ba45bc1c58029001a02742fb866918b2303463095d70fc221642b294150015004e3548048802300b402e400d800a00bc016800c801f000c0a092a300a2498a006c003005e02b40144005805200440028181000a00440038017067e003c0068661070649d4550400d800600140088007001a005c19f802f001e3c441c1853b153610ac54f400580060044003800d00321c5c356802f000a004c00d8f11028e5b54761401b8cc2000c0068005002e004400380190e2e1aac356833f0de22c94109819302b1004e0018007001a006438b86ad000a00a43788037128e000cb6a8b7c8023000c003800d00320c8400b800f00261964008808502e9004e0068029005e00d48f68787224e00e431280d1000e1bc400d8013242a12c4811401b8006001c3788fb52039004e001800d000a00bc0148035000e006438b86ad2daa0bd2008c003002e0034014802f006a001c37880390c4a0044068801906420cfc00791771372004c05c807705ea264cb7d401980ea089400340178006003400380190d5e005a00cc005003254a400380210036007c8bb401b800600740068075001e001c112832100350086001800d000201d4002801903da003c0038031004208940de8321004a10bcb2f8c4f03860b940eb8023820e1aa2010c003003a00340008005003254a40258007006202ac36e863f12c608d43999529046a07b4010802305ca313a011c30b0c82049a00ec003003a00a40008075000a00640f682132a52003c003800d006208940de8321010a026418a95090042313c08a82e5010e094c3be91cf070601f2010c1ed03fe597a00ec00300ea001400c9529001e003400380d1003a089419080210109007600680d100ea001c1128003000a0064a94800d000e0c8400e80218e62007e18a9508803b003c00dc025085e035a00cc003001a001c35580178e2e1b7c370804c801f000c006804b000e00c4055800506620cd403a8001001e0354a9481ed065202f2007c003000201d40038335066200340258031015600148bd82df01aa07b2006c0050af6001c0068331000a08e41489529007500360028239000e1c4438589030af601d4334910f0bda00345a58bb5010a02640118dbc801b091c00f4005800e0034000800f000a005c332827d0bd61c2c38883dd0032006c19d833f0b26000cab180070d1a0c3421c80f10a8246d455e401b80060064002800d002e19942f583dd000e1c44000911b013e169c1dc40198006003400280170cca17ac1ee80070e22000419a8195013e16a42a082ce802f0014006800f005e001c333824300320cdc00b8a7b15021a8c3a18a7c8033000c0038209034a0092002c003001a00bc01c8007000a58f400c99830c7e090c06883830c9219042e697c7085614f41948b8a803300340028647000e58f43618001007209f438884af067a2d9c3f2833b067e0704c18401594e229f43ae8a7a800b00343338003000e001405580010096258c36e87170d5e006431f800f001a00a4104801500360cfc0ae801d00420114153950901a20e0c27740218006001c05580010096258c31f807305760ad410a81970a260e1200ec0db0986034c101401b800e2acc07890f50986))) (q (q (ReplayFast.packedGroup 4 0x4e64807400f8072000c1db809d31ce401c00d956b309e003a008c003002200dc0098015003a407410392c8803b00449cc8012802b000c0008011002a405488190a4802b01e40088013232e112c0018011002647b43c291bb0f121db485e813d2039004e01c900b000600e4000801122064242008c02f002200e40018eff00ba009a008c003007200bc77f80271e22010c0be8ec2801355ac3c28811237600dc8019383074a0194cce400780060042000c003000a001c01c802f002600040048f03079e3c52004c003000a001c01c802f002600041bc837b0702005484a8dd31b9e410c0a887f5007a1e243c287bd237600a408d821700fe01ec00491c8802b0014001941520a60ea40144013800a000c6a783d11baa510c6f940018026001c4578015053201d41bb8021003a005400388af00020fe42bd8239221d000638882390532000403a804d059a0ec40248023189d00760018013000e22bc00a82390532000401c807506ee44e400f8047004201bc4e481c1059a0a1c1b9801d11fe54a429481410426026401483d9023663ea010c2390041007e0098007115e005411c829900ea0ddc00f80218af605b200fc00500060ddc03a8007115e0054009803922724b0c00e80df028201342a081bb005e181c014805d023614cc0448a38803b) (ReplayFast.packedGroup 3 0x17c00298e123d9002e007802d005e002a007c02f001e100c00882d5004d00469fe800f805e36ac001400d80220034017802b001e004ca6088170efe493c1098007079e15ec47f40018002440a01bc001184d00ce0008b908007000c01c8efa800b000c0028f148063001400190c0805b000c80d402580061c72011c039000a403a010c0050072423200fc0030072401a00ec0052031006e00280032151005601c80052085004e01c80051e05003e0028003005e3c52006c00f00260034002803900064252006c00d0006001401b90a900f202840a590c080274e6400280010072440c807400f801e56ec0028039001e)) (q (ReplayFast.packedGroup 2 0x17dc0018909004a024401940098716001614c8005004600040038009003900160028007805e00d400c80070116005a005d399000500060018001005e00d49cc80228003000c000802f07a6000c0948012800b0004001c02f0006003400d800500f200c432e80368007002c017801f31ce000a005c00b005e) (ReplayFast.packedGroup 1 0x290002000c00391ed0f0a46ec002802132460052002c00b000d000e0028009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42892 : (runProg 6 (evenMask 217) (s42892,get4 s42892 0) p42892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R Z7442 u80 80),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z4937 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,Z5582,Z1958,Z1958⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6710 u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3837,(R Z7731 u128 128),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5101 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),(R Z5773 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2939 121),Z6850,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4254 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,(R Z5276 u36 36),Z1501,Z1501⟩,⟨Z2406,Z6018,Z2406,Z2406⟩,⟨Z3179,Z6999,Z3179,Z3179⟩⟩,⟨⟨Z739,Z4546,Z739,Z739⟩,⟨(R u24 Z1623 24),(R Z5451 u22 22),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2583 116),Z6258,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3372,(R Z7162 u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7478 u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R u116 Z1025 116),Z5011,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z2000 101),Z5656,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,Z6737,Z2806,Z2806⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3879,(R Z7768 u128 128),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z5819,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R Z6886 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4316 u22 22),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1529,Z5338,Z1529,Z1529⟩,⟨Z2431,(R Z6043 u80 80),Z2431,Z2431⟩,⟨(R Z3210 u128 128),(R Z7036 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z781,(R Z4588 u36 36),Z781,Z781⟩,⟨Z1712,(R Z5474 u22 22),Z1712,Z1712⟩,⟨Z2639,(R Z6340 u80 80),Z2639,Z2639⟩,⟨Z3447,Z7310,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,Z7529,(R u1 Z45 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5051,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2112,(R Z5715 u36 36),Z2112,Z2112⟩,⟨Z2841,Z6777,Z2841,Z2841⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4128,(R Z7842 u128 128),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1393 91),Z5188,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z5870,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6927,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4376,Z671,Z671⟩,⟨Z1547,(R Z5378 u36 36),Z1547,Z1547⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6090,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3268,(R Z7077 u80 80),Z3268,Z3268⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4666,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R u116 Z2688 116),(R Z6532 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3509,Z7357,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3789,Z7694,(R u1 Z99 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5074,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,Z5747,Z2170,Z2170⟩,⟨(R u24 Z2874 24),Z6803,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u74 Z499 74),Z4174,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1426 91),Z5228,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z5974,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z6953,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u27 Z1572 27),(R Z5424 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2562 u52 52),Z6134,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3284,Z7125,Z3284,Z3284⟩⟩,⟨⟨Z921,Z4724,Z921,Z921⟩,⟨(R u37 Z1879 37),Z5540,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6596,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3568,Z7395,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R Z7448 u80 80),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R (R Z4956 u22 22) u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z5591,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,Z6717,Z2784,Z2784⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3858,Z7738,(R (R Z167 u8 8) u36 36)⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨(R u44 Z2242 44),(R Z5784 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2943 121),(R Z6855 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1507,(R Z5313 u22 22),Z1507,Z1507⟩,⟨Z2413,Z6023,Z2413,Z2413⟩,⟨Z3192,Z7006,Z3192,Z3192⟩⟩,⟨⟨Z764,(R Z4556 u36 36),Z764,Z764⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5456 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2587,Z6283,Z2587,Z2587⟩,⟨Z3378,Z7170,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R Z7486 u80 80),(R u65 Z29 65)⟩,⟨(R u116 Z1035 116),(R Z5017 u36 36),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 Z2054 104),Z5660,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2815,Z6743,Z2815,Z2815⟩⟩,⟨⟨(R Z298 u102 102),Z3883,(R Z7786 u128 128),(R Z298 u102 102)⟩,⟨(R u91 Z1380 91),(R Z5150 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z5839,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z6892,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z628,(R Z4328 u22 22),Z628,Z628⟩,⟨Z1534,Z5352,Z1534,Z1534⟩,⟨Z2435,Z6058,Z2435,Z2435⟩,⟨Z3234,Z7058,Z3234,Z3234⟩⟩,⟨⟨Z789,Z4608,Z789,Z789⟩,⟨(R Z1737 u38 38),(R Z5485 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2676 116),Z6362,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3460,Z7317,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,Z7536,(R u65 Z65 65)⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z2122,Z5723,Z2122,Z2122⟩,⟨Z2850,(R Z6783 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z406,Z4144,(R Z7852 u128 128),Z406⟩,⟨(R u27 Z1397 27),Z5192,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),Z5954,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,(R Z6932 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z679,Z4394,Z679,Z679⟩,⟨Z1551,Z5400,Z1551,Z1551⟩,⟨(R u121 Z2516 121),(R Z6097 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3272,Z7084,Z3272,Z3272⟩⟩,⟨⟨(R Z878 u85 85),Z4684,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1814,Z5518,Z1814,Z1814⟩,⟨(R u116 Z2692 116),Z6550,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3519,Z7364,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7700,(R u65 Z115 65)⟩,⟨(R u24 Z1208 24),Z5084,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2211,Z5751,Z2211,Z2211⟩,⟨(R u116 (R u104 Z2897 104) 116),Z6830,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u74 Z503 74),Z4182,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1430 91),Z5247,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),Z5986,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3144 121),(R Z6958 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4504,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1586 91),(R Z5429 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2567 u52 52),Z6148,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3319,Z7131,Z3319,Z3319⟩⟩,⟨⟨Z929,Z4905,Z929,Z929⟩,⟨(R u37 Z1885 37),(R Z5547 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6662,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3574,(R Z7401 u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R Z7455 u80 80),(R u1 Z17 1)⟩,⟨Z985,(R Z4962 u22 22),Z985,Z985⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5607,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2792,Z6725,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z185 72),Z3864,Z7756,(R u72 Z185 72)⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5788 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R Z6873 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4288,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1516,(R Z5321 u22 22),Z1516,Z1516⟩,⟨Z2417,(R Z6028 u128 128),Z2417,Z2417⟩,⟨Z3202,Z7024,Z3202,Z3202⟩⟩,⟨⟨Z770,(R Z4568 u36 36),Z770,Z770⟩,⟨Z1659,(R Z5462 u22 22),Z1659,Z1659⟩,⟨(R Z2618 u52 52),(R Z6312 u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3385,(R Z7296 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7516,(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5022,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z5671 u36 36),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2830,(R Z6764 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4080,Z7794,(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),Z5161,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z5849,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z6899,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4344 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1539,Z5365,Z1539,Z1539⟩,⟨(R u44 Z2441 44),Z6066,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3258 u128 128),Z7065,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z798 u8 8),Z4624,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1761 u102 102),(R Z5491 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2680 116),Z6390,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3472,Z7344,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3757,Z7555,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u24 Z1155 24),Z5061,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2148,Z5734,Z2148,Z2148⟩,⟨Z2855,(R Z6790 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),(R Z4150 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R Z5212 u22 22) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z5960,Z2358,Z2358⟩,⟨Z3105,(R Z6940 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z686,Z4416,Z686,Z686⟩,⟨(R u27 Z1558 27),Z5415,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6106,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,Z7090,Z3276,Z3276⟩⟩,⟨⟨(R Z906 u22 22),Z4700,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1848,Z5529,Z1848,Z1848⟩,⟨(R u116 Z2696 116),(R Z6566 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3525,(R Z7369 u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,Z7718,(R u65 Z125 65)⟩,⟨(R u24 (R Z1223 u22 22) 24),(R Z5091 u22 22),(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R Z2220 u108 108),(R Z5760 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),Z6837,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4198,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨Z2388,Z5991,Z2388,Z2388⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R u91 Z1596 91),(R Z5436 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,Z6162,Z2573,Z2573⟩,⟨Z3339,(R Z7136 u128 128),Z3339,Z3339⟩⟩,⟨⟨Z933,Z4910,Z933,Z933⟩,⟨(R u101 Z1896 101),Z5552,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R Z6670 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3579,(R Z7408 u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7460 u80 80) u128 128),(R u65 Z21 65)⟩,⟨(R u24 Z1006 24),(R Z5002 u36 36),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1996 101),Z5634,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2802 u102 102),(R Z6730 u128 128),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3874,Z7761,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u74 Z1350 74),Z5136,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2284 37),Z5799,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),Z6881,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4304,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1525 u22 22),Z5327,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2424,Z6032,Z2424,Z2424⟩,⟨(R Z3206 u128 128),Z7029,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4578 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5469 u22 22) u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2626 116),(R Z6327 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3437,(R Z7302 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,Z7522,(R u1 Z38 1)⟩,⟨Z1139,Z5038,Z1139,Z1139⟩,⟨(R u121 Z2096 121),(R Z5709 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,Z6770,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z334 72),Z4108,Z7835,(R u72 Z334 72)⟩,⟨(R u91 Z1389 91),Z5175,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,Z5858,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6921,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,(R Z4360 u22 22),Z666,Z666⟩,⟨Z1543,Z5371,Z1543,Z1543⟩,⟨(R u44 Z2448 44),Z6079,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3263,(R Z7071 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z803 u8 8),Z4644,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1786 u36 36),(R Z5503 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2684 116),Z6522,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3489,Z7351,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3780,(R Z7565 u128 128),(R u1 Z89 1)⟩,⟨Z1193,Z5066,Z1193,Z1193⟩,⟨(R u74 Z2161 74),Z5739,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2859,Z6796,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z492 74),Z4160,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1422 91),(R Z5218 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,(R Z5970 u80 80),Z2365,Z2365⟩,⟨(R u57 Z3117 57),(R (R Z6945 u80 80) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4432 u36 36),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u27 Z1565 27),(R Z5419 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6116,Z2547,Z2547⟩,⟨Z3280,Z7118,Z3280,Z3280⟩⟩,⟨⟨Z914,Z4714,Z914,Z914⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5534,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3550,(R Z7387 u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,Z7724,(R u65 Z130 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5095 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u44 Z2226 44),(R Z5767 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2935 121),Z6843,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z512,Z4226,Z512,Z512⟩,⟨Z1496,(R Z5270 u36 36),Z1496,Z1496⟩,⟨Z2400,Z6006,Z2400,Z2400⟩,⟨Z3173,Z6992,Z3173,Z3173⟩⟩,⟨⟨Z731,Z4538,Z731,Z731⟩,⟨(R u24 Z1614 24),(R Z5445 u22 22),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u116 Z2579 116),(R Z6234 u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3353,(R Z7144 u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z941 27),(R Z4922 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z5570,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2755,(R Z6688 u128 128),Z2755,Z2755⟩,⟨Z3596,(R Z7435 u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z7443 u80 80) u128 128),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),(R Z4952 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),Z5583,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6713,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3839,(R Z7732 u128 128),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5104,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),(R Z5778 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2940 121),Z6851,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4256 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1503,Z5285,Z1503,Z1503⟩,⟨Z2409,Z6020,Z2409,Z2409⟩,⟨Z3180,(R Z7000 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z749,Z4548,Z749,Z749⟩,⟨(R u24 Z1626 24),(R Z5452 u22 22),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2584,Z6270,Z2584,Z2584⟩,⟨Z3373,Z7164,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7480 u80 80),(R u65 Z26 65)⟩,⟨Z1029,(R Z5012 u36 36),Z1029,Z1029⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5657,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2808,Z6738,Z2808,Z2808⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3880,Z7782,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1377 27),Z5145,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),Z5820,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z6887,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4320 u22 22),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨Z2432,(R Z6044 u80 80),Z2432,Z2432⟩,⟨Z3211,(R Z7053 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z783,Z4592,Z783,Z783⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5478 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2646,(R Z6342 u80 80),Z2646,Z2646⟩,⟨Z3449,Z7311,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R Z7530 u128 128),(R u65 Z62 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5052,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2117,(R Z5716 u36 36),Z2117,Z2117⟩,⟨Z2843,(R Z6778 u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4131 u22 22),Z7846,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6929,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z673,Z4380,Z673,Z673⟩,⟨Z1548,(R Z5381 u36 36),Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z6092,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,(R Z7079 u80 80),Z3269,Z3269⟩⟩,⟨⟨(R u65 Z859 65),Z4668,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1811,Z5510,Z1811,Z1811⟩,⟨(R u116 Z2689 116),Z6534,(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3512,Z7359,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3792,Z7695,(R u1 Z101 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5077,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2171 44),Z5748,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u116 Z2886 116),Z6804,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u74 Z500 74),Z4176,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1427 91),Z5233,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),Z5975,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3138 121),Z6954,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨(R u91 Z1580 91),(R Z5425 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2563 u52 52),Z6145,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3288,Z7126,Z3288,Z3288⟩⟩,⟨⟨Z923,Z4728,Z923,Z923⟩,⟨(R u37 Z1880 37),Z5541,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),(R Z6598 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3569,(R Z7396 u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z7450 u80 80),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R Z4957 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z5601,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2786,Z6720,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z172 72),Z3859,Z7739,(R u72 Z172 72)⟩,⟨(R Z1330 u10 10),Z5115,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5785 u36 36),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z6869,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4276 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1510,(R Z5314 u22 22),Z1510,Z1510⟩,⟨Z2414,(R Z6025 u128 128),Z2414,Z2414⟩,⟨Z3193,Z7007,Z3193,Z3193⟩⟩,⟨⟨Z765,(R Z4560 u36 36),Z765,Z765⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5457 u22 22),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2592,(R Z6292 u128 128),Z2592,Z2592⟩,⟨Z3380,(R Z7171 u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R (R Z7487 u80 80) u128 128),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R Z5018 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5661,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2824,Z6745,Z2824,Z2824⟩⟩,⟨⟨Z300,Z3891,Z7788,Z300⟩,⟨(R u91 Z1381 91),(R Z5153 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z5843,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z6895,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z630,(R (R Z4330 u22 22) u36 36),Z630,Z630⟩,⟨Z1535,Z5361,Z1535,Z1535⟩,⟨(R u44 Z2436 44),Z6062,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3236,Z7059,Z3236,Z3236⟩⟩,⟨⟨Z790,Z4612,Z790,Z790⟩,⟨Z1752,(R Z5487 u22 22),Z1752,Z1752⟩,⟨(R u116 Z2677 116),Z6364,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3469,Z7318,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3753,(R Z7538 u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5057,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2128 44),Z5724,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2852,(R Z6784 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4146,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),(R Z5198 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z5955,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3074 u52 52),(R Z6935 u80 80),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z680,Z4404,Z680,Z680⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨(R u121 Z2519 121),(R Z6098 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3273,Z7085,Z3273,Z3273⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨Z1817,Z5519,Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z6562,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3521,Z7365,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,Z7702,(R u65 Z116 65)⟩,⟨(R u24 Z1210 24),(R Z5088 u22 22),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨(R u57 Z2916 57),Z6833,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4184,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨(R Z2381 u102 102),Z5987,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3149 121),Z6982,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4514 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1590 91),(R Z5430 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2568 116),Z6150,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3322,Z7132,Z3322,Z3322⟩⟩,⟨⟨Z930,(R Z4906 u22 22),Z930,Z930⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5548 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2729 101),Z6664,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3575,(R Z7402 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3637,(R Z7456 u80 80),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,(R Z4963 u22 22),Z989,Z989⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5610 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2794,Z6726,Z2794,Z2794⟩⟩,⟨⟨(R u72 Z186 72),Z3866,Z7757,(R u72 Z186 72)⟩,⟨(R u74 Z1345 74),Z5129,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2276,Z5789,Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z6875,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨Z1519,(R Z5323 u22 22),Z1519,Z1519⟩,⟨Z2418,Z6029,Z2418,Z2418⟩,⟨Z3203,Z7025,Z3203,Z3203⟩⟩,⟨⟨(R Z771 u80 80),(R Z4572 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5463 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2621 116),(R Z6314 u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3386,(R Z7297 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7517,(R u65 Z34 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5026,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z5689,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2831,Z6765,Z2831,Z2831⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4084 u36 36),(R Z7795 u128 128),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z5165,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z5850,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R Z6900 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4348 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1540,Z5366,Z1540,Z1540⟩,⟨(R u44 Z2442 44),Z6068,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3259 u128 128),Z7066,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4634,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1762,(R Z5492 u22 22),Z1762,Z1762⟩,⟨(R u116 Z2681 116),Z6394,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3473,Z7347,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3763,(R Z7556 u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 Z1157 24),Z5062,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u74 Z2150 74),Z5735,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2856,(R Z6791 u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z486 74),(R Z4152 u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1403 27),(R Z5214 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2359,Z5966,Z2359,Z2359⟩,⟨(R u57 Z3106 57),(R Z6941 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,Z4418,Z687,Z687⟩,⟨(R u27 Z1559 27),Z5416,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),(R Z6110 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3277,Z7092,Z3277,Z3277⟩⟩,⟨⟨(R Z908 u22 22),Z4704,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5530,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u116 Z2697 116),(R Z6567 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3545,Z7383,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,Z7720,(R u65 Z126 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R (R Z5092 u22 22) u36 36),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R Z2221 u108 108),(R Z5761 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),(R Z6838 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4212,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1483,Z5265,Z1483,Z1483⟩,⟨Z2389,Z5992,Z2389,Z2389⟩,⟨Z3160,Z6989,Z3160,Z3160⟩⟩,⟨⟨Z725,Z4528,Z725,Z725⟩,⟨(R u91 Z1597 91),(R Z5441 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2574,Z6164,Z2574,Z2574⟩,⟨Z3341,Z7139,Z3341,Z3341⟩⟩,⟨⟨Z934,(R Z4911 u36 36),Z934,Z934⟩,⟨(R u101 Z1897 101),Z5562,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R Z6672 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3589,(R Z7409 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7474 u80 80),(R u65 Z22 65)⟩,⟨(R Z1013 u52 52),Z5005,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1997 101),Z5636,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2803 u102 102),Z6732,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3875,(R Z7762 u128 128),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1351,(R Z5138 u36 36),Z1351,Z1351⟩,⟨(R u37 Z2285 37),Z5812,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),(R Z6882 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4308,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1526 u22 22),Z5329,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2427,Z6038,Z2427,Z2427⟩,⟨(R Z3207 u128 128),(R Z7030 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4580 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5470 u22 22) u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2627 116),(R Z6330 u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3441,(R Z7304 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,Z7525,(R u1 Z39 1)⟩,⟨Z1140,Z5039,Z1140,Z1140⟩,⟨(R u121 Z2100 121),(R Z5710 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2837,Z6773,Z2837,Z2837⟩⟩,⟨⟨(R u72 Z335 72),Z4112,(R Z7836 u128 128),(R u72 Z335 72)⟩,⟨(R u91 Z1390 91),Z5176,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6922,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,(R Z4364 u22 22),Z668,Z668⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,⟨Z2451,Z6080,Z2451,Z2451⟩,⟨Z3265,(R Z7072 u80 80),Z3265,Z3265⟩⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨(R Z1787 u36 36),(R Z5504 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2685 116),Z6524,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3491,(R Z7352 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3783,(R Z7566 u128 128),(R u1 Z90 1)⟩,⟨Z1194,Z5069,Z1194,Z1194⟩,⟨(R u74 Z2162 74),Z5743,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2861,Z6797,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z496 74),Z4162,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1423 91),(R Z5221 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R Z5971 u80 80),Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z6948,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4444,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1566 27),(R Z5420 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2551,Z6126,Z2551,Z2551⟩,⟨Z3281,Z7119,Z3281,Z3281⟩⟩,⟨⟨Z916,Z4716,Z916,Z916⟩,⟨(R u104 Z1857 104),Z5535,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u37 Z2703 37),Z6582,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3551,Z7389,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7725,Z139⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5098 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2227 44),(R Z5770 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2936 121),Z6845,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4238,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),(R Z5273 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨Z3174,Z6995,Z3174,Z3174⟩⟩,⟨⟨Z733,Z4540,Z733,Z733⟩,⟨(R u24 Z1620 24),(R Z5447 u22 22),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2580 116),(R Z6236 u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3355,Z7158,Z3355,Z3355⟩⟩,⟨⟨(R u27 Z945 27),Z4926,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z5571,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2758,Z6702,Z2758,Z2758⟩,⟨Z3598,(R Z7438 u80 80),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z7444 u80 80),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),(R Z4954 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z5584,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6715,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z165 u36 36),Z3841,Z7735,(R Z165 u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5105 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),(R Z5782 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2941 121),Z6853,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4260,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1504,Z5294,Z1504,Z1504⟩,⟨Z2411,Z6021,Z2411,Z2411⟩,⟨Z3181,Z7003,Z3181,Z3181⟩⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨Z1629,(R (R Z5454 u22 22) u36 36),Z1629,Z1629⟩,⟨Z2585,Z6274,Z2585,Z2585⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7481 u80 80),(R u65 Z27 65)⟩,⟨(R u116 Z1030 116),(R Z5013 u36 36),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5658,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2811,Z6739,Z2811,Z2811⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3881,Z7784,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1378 91),Z5146,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2296 37),Z5822,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z6890,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,(R Z4324 u22 22),Z621,Z621⟩,⟨Z1531,Z5341,Z1531,Z1531⟩,⟨Z2433,Z6046,Z2433,Z2433⟩,⟨Z3219,Z7054,Z3219,Z3219⟩⟩,⟨⟨Z784,Z4594,Z784,Z784⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5479 u22 22),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2674 116),(R (R Z6346 u80 80) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3451,Z7314,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3749,Z7533,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5054,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2118 44),Z5718,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2845,(R Z6779 u80 80),Z2845,Z2845⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4136,(R Z7847 u128 128),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1395 27),Z5190,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z5872,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6930,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z674,(R Z4382 u36 36),Z674,Z674⟩,⟨Z1549,Z5383,Z1549,Z1549⟩,⟨(R u57 Z2493 57),Z6094,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3270,(R Z7080 u80 80),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z866 65),Z4672,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,(R Z5511 u36 36),Z1812,Z1812⟩,⟨(R u116 Z2690 116),Z6536,(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3515,Z7360,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R Z7696 u128 128),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),Z5079,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2175 44),Z5749,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u104 Z2888 104),(R Z6805 u128 128),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u74 Z501 74),Z4178,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1428 91),Z5234,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),Z5976,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3142 121),Z6956,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨(R u91 Z1584 91),(R Z5427 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2564 u52 52),Z6146,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3290,(R Z7127 u128 128),Z3290,Z3290⟩⟩,⟨⟨Z926,Z4732,Z926,Z926⟩,⟨(R u37 Z1882 37),(R Z5542 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6600 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3570,(R Z7397 u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7451 u80 80),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R Z4958 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z5604,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2788,Z6721,Z2788,Z2788⟩⟩,⟨⟨(R u72 Z178 72),Z3860,(R Z7740 u128 128),(R u72 Z178 72)⟩,⟨(R Z1331 u10 10),Z5116,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5786 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2945 121),Z6871,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1512,(R Z5316 u22 22),Z1512,Z1512⟩,⟨Z2415,(R Z6026 u128 128),Z2415,Z2415⟩,⟨Z3194,(R Z7008 u128 128),Z3194,Z3194⟩⟩,⟨⟨Z766,(R Z4562 u36 36),Z766,Z766⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5460 u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2594,(R Z6294 u80 80),Z2594,Z2594⟩,⟨Z3382,(R Z7172 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7488 u80 80) u128 128),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5020 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z5662,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2828,Z6746,Z2828,Z2828⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4052,Z7789,(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R Z5156 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),Z5847,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z6896,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4332 u22 22) u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1537,(R Z5363 u36 36),Z1537,Z1537⟩,⟨Z2438,Z6064,Z2438,Z2438⟩,⟨Z3251,Z7062,Z3251,Z3251⟩⟩,⟨⟨Z793,Z4614,Z793,Z793⟩,⟨(R Z1759 u102 102),(R Z5488 u22 22),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2678 116),Z6366,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3470,(R Z7319 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,Z7552,(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5058 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2129 44),Z5728,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2853,(R Z6787 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4147,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),(R Z5208 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z5956,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u116 Z3093 116),(R Z6936 u80 80),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z681,Z4408,Z681,Z681⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R u121 Z2523 121),(R Z6099 u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3274,Z7086,Z3274,Z3274⟩⟩,⟨⟨Z898,Z4692,Z898,Z898⟩,⟨(R u104 Z1845 104),Z5521,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2694 116),Z6564,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3522,Z7367,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,Z7703,(R u65 Z117 65)⟩,⟨(R u24 Z1219 24),(R Z5089 u22 22),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2217 u108 108),(R Z5754 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),Z6834,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4188,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u21 Z1455 21),(R Z5258 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,Z5989,Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z6983,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z717,(R Z4516 u36 36),Z717,Z717⟩,⟨(R u91 Z1591 91),(R Z5431 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2570 116),Z6158,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3326,Z7134,Z3326,Z3326⟩⟩,⟨⟨Z931,Z4907,Z931,Z931⟩,⟨(R u101 Z1894 101),(R Z5549 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z6666,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3577,(R Z7405 u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7458 u80 80),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),(R Z4969 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5613 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2797,Z6728,Z2797,Z2797⟩⟩,⟨⟨Z191,Z3868,(R Z7758 u128 128),Z191⟩,⟨(R u74 Z1347 74),Z5130,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2278 37),Z5793,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z6876,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨(R Z1521 u22 22),(R Z5324 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2420,Z6030,Z2420,Z2420⟩,⟨Z3204,(R Z7026 u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z772 u80 80),(R Z4574 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5464 u22 22) u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2623 116),(R Z6325 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3388,(R Z7298 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3727,Z7519,Z35⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5029,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2086,Z5691,Z2086,Z2086⟩,⟨Z2832,Z6768,Z2832,Z2832⟩⟩,⟨⟨(R Z326 u5 5),Z4088,(R Z7796 u128 128),(R Z326 u5 5)⟩,⟨(R u91 Z1387 91),Z5171,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z5851,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z6917 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R Z4354 u22 22),Z647,Z647⟩,⟨Z1541,Z5369,Z1541,Z1541⟩,⟨Z2445,Z6077,Z2445,Z2445⟩,⟨(R Z3260 u128 128),(R Z7067 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4636,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1763 u102 102),(R Z5493 u22 22),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2682 116),(R Z6398 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3475,Z7348,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,Z7558,(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R Z5063 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u74 Z2152 74),Z5736,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2857,(R (R Z6792 u80 80) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z488 74),Z4154,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1404 27),(R Z5215 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z5968,Z2361,Z2361⟩,⟨(R u57 Z3110 57),(R Z6943 u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z691,Z4420,Z691,Z691⟩,⟨(R u27 Z1560 27),Z5417,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,(R Z6112 u80 80),Z2537,Z2537⟩,⟨Z3278,Z7093,Z3278,Z3278⟩⟩,⟨⟨Z910,Z4710,Z910,Z910⟩,⟨(R u104 Z1851 104),(R Z5532 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u116 Z2698 116),(R Z6568 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3546,Z7385,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7721,(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R Z5093 u22 22),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨Z2222,(R Z5764 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z6839,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4214 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1494 u85 85),Z5267,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,Z5994,Z2392,Z2392⟩,⟨Z3166,Z6990,Z3166,Z3166⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨(R u91 Z1598 91),(R Z5443 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2577,(R Z6166 u128 128),Z2577,Z2577⟩,⟨Z3351,Z7142,Z3351,Z3351⟩⟩,⟨⟨Z935,Z4914,Z935,Z935⟩,⟨(R u101 Z1898 101),Z5568,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2748 u85 85),Z6682,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3591,(R (R Z7410 u80 80) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7476 u80 80),(R u65 Z23 65)⟩,⟨Z1018,Z5008,Z1018,Z1018⟩,⟨(R u101 Z1998 101),Z5648,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2804 u102 102),(R Z6733 u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z247,Z3876,Z7766,Z247⟩,⟨(R u74 Z1352 74),Z5139,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2287 37),Z5813,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),(R Z6883 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4312,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1527,(R Z5330 u36 36),Z1527,Z1527⟩,⟨Z2429,(R Z6041 u80 80),Z2429,Z2429⟩,⟨(R Z3208 u128 128),Z7034,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z778,(R Z4584 u36 36),Z778,Z778⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5472 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2630 116),(R Z6332 u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3443,(R Z7305 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3743,Z7526,(R u1 Z41 1)⟩,⟨Z1141,Z5040,Z1141,Z1141⟩,⟨(R u121 Z2102 121),(R Z5713 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,Z6774,Z2839,Z2839⟩⟩,⟨⟨Z352,Z4116,Z7840,Z352⟩,⟨(R u91 Z1391 91),Z5177,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z5864,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6923,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,(R Z4368 u22 22),Z669,Z669⟩,⟨Z1545,(R Z5374 u36 36),Z1545,Z1545⟩,⟨(R u44 Z2454 44),Z6082,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3266,(R Z7073 u80 80),Z3266,Z3266⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4660,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1788 u36 36),(R Z5505 u22 22),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2686 116),Z6526,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3495,Z7353,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3784,Z7691,(R u1 Z91 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5072,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u74 Z2163 74),Z5745,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u24 Z2863 24),Z6800,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u74 Z497 74),Z4164,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1424 91),Z5224,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R Z5972 u80 80),Z2368,Z2368⟩,⟨(R u121 Z3132 121),Z6949,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4456,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1570 27),(R (R Z5421 u22 22) u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,Z6130,Z2558,Z2558⟩,⟨Z3282,Z7122,Z3282,Z3282⟩⟩,⟨⟨Z918,Z4720,Z918,Z918⟩,⟨(R u116 Z1860 116),Z5537,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u37 Z2706 37),Z6590,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3563,Z7390,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7726 u128 128),Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5099 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),(R Z5771 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2937 121),Z6846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4240,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1499 u85 85),(R Z5274 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z6010,Z2403,Z2403⟩,⟨Z3175,Z6996,Z3175,Z3175⟩⟩,⟨⟨Z734,Z4542,Z734,Z734⟩,⟨(R u24 Z1621 24),(R Z5448 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2581 116),Z6250,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨(R u27 Z954 27),(R Z4927 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z5578,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,Z6704,Z2764,Z2764⟩,⟨Z3602,(R Z7439 u80 80),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7447 u80 80),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z4955 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z5587,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2781,(R Z6716 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3854,Z7736,(R (R Z166 u8 8) u36 36)⟩,⟨Z1307,Z5108,Z1307,Z1307⟩,⟨(R u44 Z2239 44),(R Z5783 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2942 121),Z6854,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4268,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1506,Z5309,Z1506,Z1506⟩,⟨Z2412,Z6022,Z2412,Z2412⟩,⟨Z3183,Z7004,Z3183,Z3183⟩⟩,⟨⟨Z763,(R Z4554 u36 36),Z763,Z763⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5455 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2586,Z6281,Z2586,Z2586⟩,⟨Z3376,(R Z7166 u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R (R Z7482 u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u116 Z1031 116),(R Z5014 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5659,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2813,Z6742,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z287 72),Z3882,Z7785,(R u72 Z287 72)⟩,⟨(R u91 Z1379 91),Z5147,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z5834,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z6891,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z624,(R Z4326 u22 22),Z624,Z624⟩,⟨Z1533,Z5350,Z1533,Z1533⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨Z3233,Z7057,Z3233,Z3233⟩⟩,⟨⟨Z787,Z4596,Z787,Z787⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5481 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2675 116),(R (R Z6348 u80 80) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3456,Z7315,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z7534,(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z5055,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2119 44),Z5721,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2847,(R Z6782 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4140,(R Z7848 u128 128),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1396 27),Z5191,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),Z5953,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6931 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,(R Z4384 u36 36),Z675,Z675⟩,⟨Z1550,Z5399,Z1550,Z1550⟩,⟨(R u57 Z2499 57),Z6096,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3271,(R (R Z7081 u80 80) u128 128),Z3271,Z3271⟩⟩,⟨⟨(R u65 Z872 65),Z4680,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1813,Z5514,Z1813,Z1813⟩,⟨(R u116 Z2691 116),Z6546,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3517,(R Z7361 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,Z7699,(R u1 Z104 1)⟩,⟨(R u24 Z1206 24),Z5081,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6829,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u74 Z502 74),Z4180,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u91 Z1429 91),Z5236,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z5985,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3143 121),Z6957,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4476 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1585 91),(R Z5428 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2565 u52 52),Z6147,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨Z927,Z4904,Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z5544 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6654,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3572,(R Z7400 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R (R Z7452 u80 80) u128 128),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R Z4959 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5605,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2790,Z6722,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z184 72),Z3861,Z7754,(R u72 Z184 72)⟩,⟨(R Z1332 u10 10),Z5125,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u44 Z2246 44),(R Z5787 u36 36),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),Z4284,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,(R Z5320 u22 22),Z1513,Z1513⟩,⟨Z2416,(R Z6027 u128 128),Z2416,Z2416⟩,⟨Z3201,Z7022,Z3201,Z3201⟩⟩,⟨⟨Z768,(R Z4564 u36 36),Z768,Z768⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5461 u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2616 u52 52),(R Z6310 u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3384,(R Z7293 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7512,(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5021,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z5668 u36 36),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2829,(R Z6747 u128 128),Z2829,Z2829⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4060,(R Z7790 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z5158,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z5848,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),Z6898,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4342 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1538,Z5364,Z1538,Z1538⟩,⟨Z2439,Z6065,Z2439,Z2439⟩,⟨Z3257,Z7063,Z3257,Z3257⟩⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨(R Z1760 u102 102),(R Z5490 u22 22),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2679 116),Z6378,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3471,Z7343,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7554,(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),Z5059,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2131 44),Z5731,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2854,(R Z6788 u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4148,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1400 27),(R Z5211 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,Z5958,Z2356,Z2356⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6937 u80 80),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z685,Z4412,Z685,Z685⟩,⟨(R u27 Z1554 27),Z5413,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z6100 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3275,Z7089,Z3275,Z3275⟩⟩,⟨⟨(R Z904 u22 22),Z4696,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u116 Z1847 116),Z5525,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),(R Z6565 u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3524,Z7368,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R Z7704 u128 128),(R u65 Z118 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5090 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2219 u108 108),(R Z5757 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z6836,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4190,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨Z2385,Z5990,Z2385,Z2385⟩,⟨Z3155,Z6986,Z3155,Z3155⟩⟩,⟨⟨(R Z721 u80 80),Z4520,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5432 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2571 116),Z6160,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3337,Z7135,Z3337,Z3337⟩⟩,⟨⟨Z932,Z4909,Z932,Z932⟩,⟨(R u101 Z1895 101),(R Z5550 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z6668,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3578,(R Z7406 u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7459 u80 80),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),Z4991,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1995 101),(R Z5616 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2800 u102 102),Z6729,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3873,Z7760,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u74 Z1349 74),Z5135,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u37 Z2281 37),Z5798,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),(R Z6877 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z570,Z4300,Z570,Z570⟩,⟨(R Z1524 u22 22),(R Z5325 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2421,Z6031,Z2421,Z2421⟩,⟨(R Z3205 u128 128),Z7028,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4576 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5465 u22 22) u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2624 116),(R Z6326 u80 80),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3390,(R Z7301 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7521 u128 128),(R u1 Z36 1)⟩,⟨Z1138,Z5033,Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z5703,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2833,Z6769,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z331 72),Z4096,Z7834,(R u72 Z331 72)⟩,⟨(R u91 Z1388 91),Z5174,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z5852,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z6918,Z2998,Z2998⟩⟩,⟨⟨Z665,(R Z4356 u22 22),Z665,Z665⟩,⟨Z1542,Z5370,Z1542,Z1542⟩,⟨(R u44 Z2447 44),Z6078,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3262 u128 128),(R Z7068 u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z802 u8 8),Z4640,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,(R Z5496 u22 22),Z1765,Z1765⟩,⟨(R u116 Z2683 116),Z6510,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3488,Z7350,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R Z7560 u128 128),Z88⟩,⟨(R u21 Z1164 21),Z5065,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2160,Z5737,Z2160,Z2160⟩,⟨Z2858,Z6795,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z489 74),Z4156,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1421 91),(R Z5216 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R Z5969 u80 80),Z2362,Z2362⟩,⟨(R u57 Z3112 57),(R Z6944 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4428,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1564 27),(R Z5418 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z6114,Z2541,Z2541⟩,⟨Z3279,(R Z7094 u128 128),Z3279,Z3279⟩⟩,⟨⟨Z911,Z4712,Z911,Z911⟩,⟨(R u116 Z1854 116),Z5533,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2699 116),Z6577,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3547,Z7386,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R Z7722 u128 128),(R u65 Z129 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5094 u22 22),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 Z2224 44),(R Z5765 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),Z6842,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4216 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1495 u85 85),(R Z5269 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2398,Z5996,Z2398,Z2398⟩,⟨Z3172,(R Z6991 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z728,Z4536,Z728,Z728⟩,⟨Z1606,(R (R Z5444 u22 22) u36 36),Z1606,Z1606⟩,⟨(R u116 Z2578 116),(R Z6168 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3352,Z7143,Z3352,Z3352⟩⟩,⟨⟨Z936,Z4917,Z936,Z936⟩,⟨(R u101 Z1899 101),Z5569,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,(R Z6686 u128 128),Z2753,Z2753⟩,⟨Z3595,(R Z7434 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7477 u80 80),(R u65 Z24 65)⟩,⟨(R u116 Z1019 116),Z5009,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1999 101),(R Z5653 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2805 u102 102),Z6734,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3877,(R Z7767 u128 128),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1353 74),Z5141,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2290 37),Z5816,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4314 u22 22),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1528,Z5337,Z1528,Z1528⟩,⟨Z2430,(R Z6042 u80 80),Z2430,Z2430⟩,⟨Z3209,(R Z7035 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z780,(R Z4586 u36 36),Z780,Z780⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5473 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R Z6338 u80 80),Z2632,Z2632⟩,⟨Z3446,(R (R Z7306 u80 80) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,Z7528,(R u1 Z42 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5041,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5714 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2840,Z6776,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z380 72),Z4124,(R Z7841 u128 128),(R u72 Z380 72)⟩,⟨(R u91 Z1392 91),Z5187,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6926,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,Z4372,Z670,Z670⟩,⟨Z1546,(R Z5375 u36 36),Z1546,Z1546⟩,⟨(R u104 Z2463 104),Z6084,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3267,(R Z7076 u80 80),Z3267,Z3267⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4664,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1789 u36 36),(R Z5507 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2687 116),(R Z6530 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3496,Z7356,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,Z7692,(R u1 Z92 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5073 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2164 u108 108),Z5746,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u24 Z2868 24),Z6801,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u74 Z498 74),Z4168,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1425 91),(R Z5225 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z5973,Z2371,Z2371⟩,⟨(R u121 Z3136 121),Z6950,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4460,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1571 27),(R Z5422 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z6132,Z2560,Z2560⟩,⟨Z3283,Z7123,Z3283,Z3283⟩⟩,⟨⟨Z920,Z4722,Z920,Z920⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5538,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u37 Z2708 37),Z6594,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3564,(R Z7391 u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,Z7730,(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5100 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),(R Z5772 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2938 121),(R Z6847 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4244,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,(R Z5275 u36 36),Z1500,Z1500⟩,⟨Z2404,Z6012,Z2404,Z2404⟩,⟨Z3178,Z6998,Z3178,Z3178⟩⟩,⟨⟨Z737,Z4544,Z737,Z737⟩,⟨Z1622,(R Z5450 u22 22),Z1622,Z1622⟩,⟨(R u116 Z2582 116),Z6254,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3359,Z7161,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z964 91),Z4930,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5579,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6706 u128 128),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3603,(R Z7441 u80 80),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42892 ok42892)
