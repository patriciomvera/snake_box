import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s34404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 8781641074365243818044) (lf 57349)) (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901280) (lf 123158725001312) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9150634525732254580904) (lf 5903651734897633214476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490004101) (lf 3457381) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279962468488) (lf 9371702679952213475356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443482325) (lf 1112518859460280328) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 8191048001141289992206) (lf 2023669) (lf 2023669))) (node (node (lf 2080563219) (lf 954870333855924252) (lf 2080563219) (lf 2080563219)) (node (lf 417831) (lf 9372062967922403770396) (lf 417831) (lf 417831)) (node (lf 1135030266232520916) (lf 12617932860) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816731) (lf 140747824168986) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345229) (lf 1026927929907249210) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311901) (lf 1035920280788975656) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162274341) (lf 1112516666208354398) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808625) (lf 8707908125872637149216) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335431) (lf 3506487) (lf 9445804930211334963268) (lf 1335431)) (node (lf 125906229436579) (lf 900818891721572376) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 1035944470044786772) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8191075021639542636556) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 3441009) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 8412499009715336232988) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272537) (lf 1112516660705427468) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 103363622961166) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 1008893185466564638) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 14899142750) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 8560280126788628873242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326811) (lf 116561655914580) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 9298113870836938735660) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079461) (lf 8559928836122088685576) (lf 134706081079461) (lf 134706081079461)) (node (lf 116061638510497148659695712) (lf 8707745998485074772004) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1155205) (lf 3293509) (lf 9445804944504986124382) (lf 1155205)) (node (lf 3154452519) (lf 8486511163792654336024) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 9150612004428334268512) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 130307833233580) (lf 130851279847436) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155209) (lf 3539321) (lf 1155209) (lf 1155209)) (node (lf 1360121175480778766) (lf 7896071240443822080028) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 104576584825608357357961242) (lf 999897533097164814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 8707745986390446866446) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073885339) (lf 1144021519011135528) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 900822191330246696) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 882808893070671932) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 8707601881097975398432) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528793629) (lf 1144030866671910996) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 1135006070466281524) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365787996386) (lf 107761266884616) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 8412426952121298173980) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698586323) (lf 1144050653250650224) (lf 14698586323) (lf 14698586323)) (node (lf 131407344877742) (lf 8191345237617185357836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147990681) (lf 878287699444989976) (lf 12147990681) (lf 12147990681)) (node (lf 1532083) (lf 9298122869240100470812) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 12013797408) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 6936696432321592819738) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 878304193998700596) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 9150539916047970631720) (lf 16845856923) (lf 16845856923)) (node (lf 6913040483) (lf 1112518863486812228) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985951) (lf 8117450185926272122912) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454623) (lf 1117018065000661092) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 1008911877164236864) (lf 17114325167) (lf 17114325167)) (node (lf 13282196226605860044900) (lf 1044909887320539144) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260685) (lf 129757271130206) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3424553) (lf 1062957271447289924) (lf 90119)) (node (lf 29139809902627) (lf 7895918115857467949080) (lf 29139809902627) (lf 29139809902627)) (node (lf 811075) (lf 125357748256868) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 693631313126834188) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490135177) (lf 3424615) (lf 13490135177) (lf 13490135177)) (node (lf 12550774947) (lf 7822194192156302082076) (lf 12550774947) (lf 12550774947)) (node (lf 5839151175) (lf 1153057303420731400) (lf 5839151175) (lf 5839151175)) (node (lf 2007219) (lf 7231844330904412749838) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 1035935127148740636) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 9150341752166807830558) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 13154312260) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9372081034554964132026) (lf 8560136011600552755226) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687708) (lf 1134999473396514856) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 128108474425541) (lf 1112519964743286878) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023743041) (lf 11006427172) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1071977664975962182) (lf 1597603)) (node (lf 125906229469349) (lf 9150422813661565763608) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 1135023662652325972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722662957) (lf 6936714439023520940044) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218149) (lf 9371729701549977747484) (lf 15906218149) (lf 15906218149)) (node (lf 8120868889) (lf 720654009127665678) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 122055320911886) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 878300894658461736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 1116979577060458526) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 15570231400) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 8781650062872800903194) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218076303) (lf 125357748936804) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472877) (lf 9297996778346138517550) (lf 139101174472877) (lf 139101174472877)) (node (lf 9003074085041039229092) (lf 8707556831907562078216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969569) (lf 8707854084876131860516) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 1026904285441196056) (lf 11745435815) (lf 11745435815)) (node (lf 15705260226) (lf 1135030259722092640) (lf 15705260226) (lf 15705260226)) (node (lf 1957999) (lf 8117414146134136815628) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 12819226767) (lf 9371810766343270563868) (lf 12819226767) (lf 12819226767)) (node (lf 14832853147) (lf 1153057303823384590) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 1152999578522927118) (lf 16443416757) (lf 16443416757))) (node (node (lf 981871590655615122) (lf 109964250415148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 9150422822457658785832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838113) (lf 999902477677985843) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131228) (lf 120957017227296) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342732825) (lf 117660831318102) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 954865383100809274) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 127552476479496) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326211) (lf 14764703814) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440740) (lf 6346436651858344083484) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8043744303020015894674) (lf 135802302988339) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 9445723834631716569100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670937) (lf 954870333587488792) (lf 14295670937) (lf 14295670937)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492372788973043740) (lf 87965628260384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284664) (lf 8707583863400931000346) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638235) (lf 1008913530995081268) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 8412679160297501147176) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 120958292295750) (lf 15369789603) (lf 15369789603)) (node (lf 140204578824415) (lf 8781532972581023940640) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12953329821) (lf 1117019164512288870) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705601592) (lf 1116998268758130752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608659657) (lf 8191345235418162102280) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211535) (lf 130857453863016) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 8707854102468317904964) (lf 548883)) (node (lf 55528894308389) (lf 7822176175558769311768) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 136352864600176) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 8781343810401557757964) (lf 15906726115) (lf 15906726115))) (node (node (lf 122891) (lf 3244397) (lf 122891) (lf 122891)) (node (lf 102266259734690) (lf 8486276978811053899804) (lf 102266259734690) (lf 102266259734690)) (node (lf 135254830145746) (lf 12013633548) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023603) (lf 90169483231246) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 1144021518205829148) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 8265006123018195828766) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 974918) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 8560172040397571784730) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 17044242358287) (lf 963877535526600768) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 125909316706469) (lf 8190984947447971807240) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590849) (lf 129753378816036) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1153043558988234822) (lf 2483101701)) (node (lf 125906229436549) (lf 1008916277895102488) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 9372081013107238862932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 9445471633052583362572) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671480967) (lf 3506547) (lf 10671480967) (lf 10671480967)) (node (lf 103915460010125) (lf 7822257242551085383708) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549304248956272664) (lf 1112479277443743758) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564565) (lf 140747018862606) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673615379) (lf 954870334661230632) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639529) (lf 7822194198753371848744) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621446814) (lf 15972810803) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 9445804907121590779930) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 138551888470140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 7084387492795500675124) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041038983332) (lf 8117288043145546956808) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751809) (lf 120958896275516) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 1116976278525575192) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1035953266137808996) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 8560172032700990390284) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1728659) (lf 3539325) (lf 1728659) (lf 1728659)) (node (lf 131404458745999) (lf 109961632677916) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569883) (lf 12013748250) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 8707863079980758712334) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 107213927350316) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281242) (lf 1026930677478359080) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821471) (lf 990899676335603763) (lf 17248821471) (lf 17248821471)) (node (lf 9335178535360133824700) (lf 130852622024736) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 1035930176393625658) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 8117414143935113560072) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 15972810822) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 7822176177757792567324) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241820741) (lf 9127780360) (lf 6241820741) (lf 6241820741)) (node (lf 13577380161132323242088) (lf 8707908114877520871436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 954848893111255172) (lf 1035935126880305176) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12685090997) (lf 9371972895929856196636) (lf 12685090997) (lf 12685090997)) (node (lf 123709890977949) (lf 11006271524) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523849851) (lf 103364428267546) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 1116999922052169780) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504349) (lf 8412724196293774934056) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 1044956071842349148) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 1062937480237989920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813465) (lf 138551552344176) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744801) (lf 9372062987713613070400) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608430249) (lf 8781650052977196253192) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326231) (lf 140753461313646) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 8707863109667572662340) (lf 1204357)) (node (lf 95119098552483) (lf 8486258962213521129496) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 9150548947436481200212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846282987) (lf 6936696424625011425292) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 3244399) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128655344124066) (lf 9371720694350722990108) (lf 128655344124066) (lf 128655344124066)) (node (lf 6510272597) (lf 98415686500364) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 8191093037137563779086) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 963877533244899358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1135017067864358942) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 14764925020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366077) (lf 999883785980395546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52231030431771) (lf 107215269527616) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399665309) (lf 9298023798844391161900) (lf 103916399665309) (lf 103916399665309)) (node (lf 134705812644037) (lf 5903597689503081414664) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926621089889) (lf 8117414159328276348964) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8781650099156684619868) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 1117010363386036310) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639781) (lf 120955675049996) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171597) (lf 3408249) (lf 1171597) (lf 1171597)) (node (lf 1062952877763625100) (lf 9150422815860589019164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255152219) (lf 16577052686) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 882783596988366862) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897477251082) (lf 1035935127954047016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 900818892795314216) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 17180917811) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 738678304516898848) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 1026937276360065108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 963880283500363828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029808365639) (lf 8117306057544056471560) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157564759124410560) (lf 140750105870396) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 900806797361922076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1835208) (lf 1135033558256975974) (lf 1835208) (lf 1835208)) (node (lf 110620845065368920025317422) (lf 999876089399001100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147957907) (lf 3441023) (lf 12147957907) (lf 12147957907)) (node (lf 483379) (lf 8412670146501176623132) (lf 483379) (lf 483379)) (node (lf 68725718605853) (lf 990876586591281178) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023639) (lf 9445777878926756741134) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 109964250431534) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107355) (lf 1135017068535447592) (lf 12685107355) (lf 12685107355)) (node (lf 15101304993) (lf 1112511166905303108) (lf 15101304993) (lf 15101304993)) (node (lf 115457138711704186634747998) (lf 8117414157129253093408) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 1135009369001164858) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 8707745983091911983112) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326217) (lf 129757136912476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13490004103) (lf 3342687) (lf 13490004103) (lf 13490004103)) (node (lf 128104447385737) (lf 8486258964412544385052) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832804051) (lf 1112496869227397128) (lf 14832804051) (lf 14832804051)) (node (lf 1657395039200706664) (lf 6051225688587089690638) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 954862087519273092) (lf 878300893853155356) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443220149) (lf 1116978477548830748) (lf 16443220149) (lf 16443220149)) (node (lf 139103322218709) (lf 846775147242684452) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 122056126218266) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684894365) (lf 109964250529850) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930430971941) (lf 1112518865097424988) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841401) (lf 8707854082677108604960) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 1035945575461994582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835670185) (lf 9445777875628221857800) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277083) (lf 8781532987974186729532) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 990899676335620164) (lf 90117)) (node (lf 15235080355) (lf 8264843990133075312664) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 1117015866312949856) (lf 565315) (lf 565315)) (node (lf 1117020816129196200) (lf 84671790792716) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 6420241642551826022428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16443416773) (lf 1071955126732570632) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 6051252710184853962766) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 963877533110681628) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 9372080982320913285148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 16577429564) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816699) (lf 7231970438291049119770) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607389) (lf 1035935129162006586) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810925) (lf 9150620980841263448104) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 1062971565098647603) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023808609) (lf 8781695102167609573408) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597575) (lf 3522871) (lf 999920069864292422) (lf 1597575)) (node (lf 99517413531813) (lf 9150395792063801491480) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 9150621005030519259220) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 59930565189677) (lf 8560009903114404757516) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 94568470126724) (lf 3457393) (lf 94568470126724) (lf 94568470126724)) (node (lf 59927477723149) (lf 783712104586002460) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885273) (lf 1112518859728715788) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 107761669537806) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780617) (lf 1135014319085289502) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 1035914783230836766) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 16577708126) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672121417788) (lf 8707854079378573721626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606352326807) (lf 117661166649355) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138589) (lf 9371900847131911159852) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497435301) (lf 84671522357256) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002361) (lf 990882084149575716) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 1008889886931681304) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 9298185957018279116896) (lf 1794243) (lf 1794243)) (node (lf 138554371817644) (lf 140746884644876) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1319053) (lf 3187075) (lf 1319053) (lf 1319053)) (node (lf 1360147564766552102) (lf 8265006121918684200988) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14967087323) (lf 1112511163281424398) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8781532962685419290638) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 878300894926897196) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 1112496872717058108) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 103364830920736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749209) (lf 1008923977362178134) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 9298023806540972556346) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394278) (lf 9127378952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 129755526299716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 711654510547943452) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698602707) (lf 1144052852273938544) (lf 14698602707) (lf 14698602707)) (node (lf 139654017663150) (lf 8560280119092047478796) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14295474329) (lf 878288798956634136) (lf 14295474329) (lf 14295474329)) (node (lf 1466531) (lf 8412724189696705167388) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 10738393120) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956185273) (lf 7231844337501482516506) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384602653) (lf 878307492533633076) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 9298113868637915480104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 1071964475467087940) (lf 7181492323) (lf 7181492323)) (node (lf 141304358985919) (lf 8191237162221244547104) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10805813401) (lf 1135032463510175844) (lf 10805813401) (lf 10805813401)) (node (lf 17114325151) (lf 9150593972437638709312) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960349040680) (lf 1062924286098456584) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293453) (lf 130856782774366) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3457321) (lf 1071964470836248644) (lf 155655)) (node (lf 55528088969251) (lf 8264852997332330070040) (lf 55528088969251) (lf 55528088969251)) (node (lf 1614019) (lf 1117018065336205412) (lf 1614019) (lf 1614019)) (node (lf 7315742819) (lf 8117261023746805940236) (lf 7315742819) (lf 7315742819))) (node (node (lf 13490266249) (lf 3309929) (lf 13490266249) (lf 13490266249)) (node (lf 15772000419) (lf 7895981168451274506268) (lf 15772000419) (lf 15772000419)) (node (lf 6376054855) (lf 806222408020246540) (lf 6376054855) (lf 6376054855)) (node (lf 2056439) (lf 720654010402734094) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 107212853608476) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 9297942726354516951070) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 16577495108) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 882790194058133530) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 1144021520219095098) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919622172) (lf 9298275998224501112872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108474425509) (lf 1112519965414375528) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023611969) (lf 120957285662756) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 873787397950718084) (lf 3309885) (lf 1153042459476590662) (lf 873787397950718084)) (node (lf 125905424130181) (lf 900825488791437336) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276495052932) (lf 1144030862041284692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930605) (lf 7231862344203410636812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684992653) (lf 9150395794262824747036) (lf 12684992653) (lf 12684992653)) (node (lf 8120967193) (lf 806232303759261710) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 127552879132686) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 878304193193394216) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 1134993975838375966) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479638) (lf 16577790056) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768221) (lf 9445732849527552720922) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122608365592731) (lf 126457260564582) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 9150539919346505515054) (lf 103915996946589) (lf 103915996946589)) (node (lf 8707908163813707907236) (lf 8781343808202534502408) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358969537) (lf 8781650068370359042084) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 11342766215) (lf 9150611964845915668504) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 1144037459111051360) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 8781496932788888633356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 963880281889751068) (lf 16040583343) (lf 16040583343)) (node (lf 14967070931) (lf 720660606197432346) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8191345238716696985614) (lf 991351) (lf 991351))) (node (node (lf 981886983952629915) (lf 1008913530458210348) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 9297996775047603634216) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 1044938479656304700) (lf 15101321437) (lf 15101321437)) (node (lf 9445872513900345131196) (lf 122056528871456) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528777241) (lf 1117010368419266646) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 9150539925943575281722) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 14898937926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920940888539839889416) (lf 6420223628153316507676) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1744981) (lf 806221308240166920) (lf 1744981) (lf 1744981)) (node (lf 70926084202605) (lf 8560289126291302236172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14295670941) (lf 963877532842246168) (lf 14295670941) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 1026906484464451612) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441811996) (lf 135800424022048) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682651) (lf 1026927929504596020) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 8486466136592473571368) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 122052099489843) (lf 15772475619) (lf 15772475619)) (node (lf 140203773386943) (lf 990879885126320160) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813469) (lf 1135033563021803622) (lf 15100813469) (lf 15100813469)) (node (lf 11806492703664705568800) (lf 1135012667536048192) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108608659625) (lf 9445723832432693313544) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244303) (lf 140753058660456) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3375413) (lf 8781641078763290329156) (lf 548899)) (node (lf 55528894341157) (lf 7895963151853741735960) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 138551887888496) (lf 55531042021381) (lf 55531042021381)) (node (lf 16846266603) (lf 9445426597056309575692) (lf 16846266603) (lf 16846266603))) (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 128654538801314) (lf 774704905331245084) (lf 128654538801314) (lf 128654538801314)) (node (lf 1108007568553951382) (lf 9396215820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 6936714440123032567822) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 878294296917508126) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 963880282023968798) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 2023494) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 8707745992987516633114) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882915351) (lf 1008913531800387648) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 8707493781512778776584) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525345) (lf 130852890460196) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1071986461069115462) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 109961364242456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 1008923971792142422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 103363488743436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222791) (lf 3539315) (lf 11745222791) (lf 11745222791)) (node (lf 130304812884133) (lf 8264979100320919928860) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549304248956256280) (lf 9529876494) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852564533) (lf 7231970431693979353102) (lf 7852564533) (lf 7852564533))) (node (node (lf 50029859659795) (lf 963877533915988008) (lf 50029859659795) (lf 50029859659795)) (node (lf 8120639513) (lf 8412490009113151242280) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 15973376110) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067049149) (lf 90170691190816) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8191210140627843104918) (lf 139651400097918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 9150422829054728552500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 8707583853505326350344) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 122058407919676) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 9298275989428408090648) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 9150621013826612281444) (lf 6375989263) (lf 6375989263)) (node (lf 69826438324271) (lf 8707745985290935238668) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 1117002669220626460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 10335739930) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8781650056275731136526) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 1116999921515298860) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 1035937876733116456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321377) (lf 990899682174271556) (lf 15101321377) (lf 15101321377)) (node (lf 9445872510601273245884) (lf 140748226822176) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10625756967207516209176) (lf 1035951072684589152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 9150620990736868098106) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642343) (lf 8781496930589865377800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 17180917830) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972293469052934) (lf 3244383) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104447402149) (lf 7895963154052764991516) (lf 128104447402149) (lf 128104447402149)) (node (lf 7852499029) (lf 16577003528) (lf 7852499029) (lf 7852499029)) (node (lf 13577380161132323242088) (lf 8781695091172493295628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 954862087519273106) (lf 107212585173016) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622757) (lf 1035913683719208988) (lf 12416622757) (lf 12416622757)) (node (lf 139103053766869) (lf 12013830180) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 107762474844186) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 8486511172588747358248) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 1112516666074136668) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881518900173848766) (lf 1153009474127577120) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454617) (lf 139651063988336) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 9372081002112122585152) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899593) (lf 9445732839631948070920) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162395) (lf 882808885755805756) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8781650085962545086532) (lf 1335429)) (node (lf 99517145063587) (lf 756688307798474776) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 8412724220483030745172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 7231844329804901122060) (lf 1958123) (lf 1958123))) (node (node (lf 1206988891270258698) (lf 3285391) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417261) (lf 6862972507520915324956) (lf 1417261) (lf 1417261)) (node (lf 8120885333) (lf 990890333708189708) (lf 8120885333) (lf 8120885333)) (node (lf 1859763) (lf 8707601871202370748430) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1144024267119116318) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 16577691740) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727329235005) (lf 1071941381092065306) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572064459407374) (lf 1116999922857476160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 8265096202707324796972) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 78074452492296) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089857) (lf 882795691616272420) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122437) (lf 3195205) (lf 8781695135152958406748) (lf 1122437)) (node (lf 8412526040113556504708) (lf 9150539907251877609496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012041) (lf 1144031961552912470) (lf 15638012041) (lf 15638012041)) (node (lf 130307900350637) (lf 122055186694156) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1171593) (lf 3424633) (lf 1171593) (lf 1171593)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 882803942785318926) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 8117450176030667472910) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957988797898440714) (lf 107213658914856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 810740299420041256) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 17181335680) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 8117306070738196004896) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 116561319690324) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 9298167918430513791028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214782563847118798886) (lf 8191093033839028895752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124213952) (lf 13153910852) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 1144040757645934694) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1044912086343794700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295441555) (lf 3473791) (lf 14295441555) (lf 14295441555)) (node (lf 417827) (lf 954848890426392604) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 806234503990509600) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 9445804900524521013262) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 1035935128356700206) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845873339) (lf 7896161319033439420456) (lf 16845873339) (lf 16845873339)) (node (lf 141302345474209) (lf 1044942877702815812) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 8560136014899087638560) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9298276008120105762874) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227497) (lf 8781532959386884407304) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178765) (lf 130856648556636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 828755251310133384) (lf 756690506821730332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916741) (lf 74771488727048) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 84671925010446) (lf 1007733) (lf 1007733))) (node (node (lf 1237015) (lf 878304192388087836) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 1134992876326748188) (lf 16443154597) (lf 16443154597)) (node (lf 123709890928797) (lf 882803944261713956) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 127553684439066) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832378013) (lf 954870335869190202) (lf 14832378013) (lf 14832378013)) (node (lf 35738221977629) (lf 8486529186987256873000) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731139018789) (lf 1071977669606621276) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841393) (lf 8781641058972081029152) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11208532131) (lf 5829873772398985314328) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 117661166862422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 8781713103371979554824) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 9445615774628938547260) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 999906875724578884) (lf 155653)) (node (lf 1859747) (lf 702645112269930520) (lf 1859747) (lf 1859747)) (node (lf 581699) (lf 1135030264822464608) (lf 581699) (lf 581699)) (node (lf 1117020815994978472) (lf 6936669403027247153164) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 110511187370117) (lf 3359079) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468579) (lf 6862963500321660567580) (lf 11745468579) (lf 11745468579)) (node (lf 1098999269653364932) (lf 1112519958971924488) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007267) (lf 87970459942926) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 1008913529384468508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515699) (lf 8486258965512056012830) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 13153894451) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846250171) (lf 846761397039104026) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 107214866874426) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 9298194933431208296488) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280612) (lf 1062971569863491678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808577) (lf 103365099356196) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1044956066809086022) (lf 1335443)) (node (lf 95119098552453) (lf 9297969744653746339864) (lf 95119098552453) (lf 95119098552453)) (node (lf 954873085387358340) (lf 9298194957620464107604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792478765) (lf 8707583855704349605900) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 12684992677) (lf 9150368772665060474908) (lf 12684992677) (lf 12684992677)) (node (lf 8120967253) (lf 1071955127001006092) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 9530032142) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 9150620975343705309214) (lf 3825639465) (lf 3825639465)) (node (lf 122610245099679) (lf 15570108467) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852565098911132447113276) (lf 8781641055673546145818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122608365609119) (lf 117661167542358) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 9298167914032467279916) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705543946405) (lf 6936669400828223897608) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002337) (lf 1062939679261245476) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 6912598055) (lf 9150593950447406153752) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 9150621011627589025888) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598572) (lf 7231970430594467725324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1319049) (lf 3219847) (lf 1319049) (lf 1319049)) (node (lf 11745419407) (lf 864776897878818844) (lf 11745419407) (lf 11745419407)) (node (lf 14832853203) (lf 1071955127135223822) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 9445615749340171108366) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073901723) (lf 878304193461829676) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 8486340035802906968104) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 103358791122995) (lf 6510321697) (lf 6510321697)) (node (lf 139104664395965) (lf 107762877497376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 53328528793625) (lf 1026938375871692886) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 963880283903017018) (lf 4228341807) (lf 4228341807)) (node (lf 1108013067185963174) (lf 120955406614536) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3252619) (lf 130855037943876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9150296715071022415900) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 9372081032898448162936) (lf 14430134419) (lf 14430134419)) (node (lf 139654017630382) (lf 8707854071681992327180) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12147957893) (lf 878307490654584856) (lf 12147957893) (lf 12147957893)) (node (lf 1466515) (lf 1008892085954936860) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 16577200160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284712) (lf 8117288053041151606810) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569869) (lf 109964250480692) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 9371900844932887904296) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 1112519962998456388) (lf 15504023779) (lf 15504023779)) (node (lf 141304358887647) (lf 8560172043696106668064) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893785) (lf 1144039662764933220) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028456) (lf 1071931485487415304) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326221) (lf 140752387571806) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286727) (lf 3522857) (lf 1153029265336877124) (lf 286727)) (node (lf 29140078370853) (lf 711652311524687896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 126457259884646) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 8191048000041778364428) (lf 8255283307) (lf 8255283307))) (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772115117) (lf 8264916049926136627228) (lf 15772115117) (lf 15772115117)) (node (lf 5839052823) (lf 1112479277309526028) (lf 5839052823) (lf 5839052823)) (node (lf 2023651) (lf 8191075022739054264334) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 9150395795362336374814) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 573491) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 8117450182627737239578) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165851) (lf 109964250579008) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714816837451367415836) (lf 6862999537914772619308) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681093) (lf 76974940848136) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590897) (lf 122056797306916) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1044957166320730182) (lf 1089541)) (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511682) (lf 9298276022413756923988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792429613) (lf 8560027917512914272268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906349229) (lf 9297969746852769595420) (lf 15906349229) (lf 15906349229)) (node (lf 1549304248956272724) (lf 720654013691068430) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566549) (lf 129751902421006) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 878307491728326696) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 9298275992726942973982) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 15839158380) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768189) (lf 8707908122574102265882) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365592719) (lf 13423370352) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 9298194936729743179822) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 6051252706886319079432) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358772929) (lf 107764756545596) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1035911484695953432) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 9298276029010826690656) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 882782497476739084) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (node (lf 16040452239) (lf 1026930676673052700) (lf 16040452239) (lf 16040452239)) (node (lf 16846151899) (lf 738675004706947098) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8560280120191559106574) (lf 1040503) (lf 1040503))) (node (node (lf 981886983818403986) (lf 1026927928967725100) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 8265006128515753967656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490653) (lf 107764152582212) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345000124) (lf 127554087092256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 9298113878533520130106) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 130851011411976) (lf 62129454243941) (lf 62129454243941)) (node (lf 3383707) (lf 15570108486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10920940896786378440712) (lf 6862945485923151052828) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241820755) (lf 9127223304) (lf 6241820755) (lf 6241820755)) (node (lf 70926084202601) (lf 8707863078881247084556) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14295670917) (lf 1008913529116033048) (lf 14295670917) (lf 14295670917)) (node (lf 11363716797751741530148) (lf 9150611967044938924060) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890978005) (lf 990879885126164512) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315186360) (lf 8117306067439661121562) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361549) (lf 1035935128759353396) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 963862686750916648) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 140749501890630) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106334) (lf 999887084515278880) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454621) (lf 1144040762276560998) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1144019866925006912) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835915977) (lf 8560289124092278980616) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260687) (lf 130857722298476) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 9445723865418042146884) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8264898033328603856920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221260487139394) (lf 1135043458961997944) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941739) (lf 6051252709085342334988) (lf 1941739) (lf 1941739))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 9150359765465805717532) (lf 128655344124076) (lf 128655344124076)) (node (lf 135254360342678) (lf 16577036300) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056403) (lf 7231862345302922264590) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 878307491057238046) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 109961766895646) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 14764703795) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 8781532969282489057306) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 34636696870927) (lf 1026927930309902400) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472891) (lf 7822257251347178405932) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132933) (lf 8781280757807751200776) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889525313) (lf 140748495257636) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8560289170271767347292) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 1117002668952191000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012101) (lf 9150593984532266614870) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 107761535320076) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745353871) (lf 3252619) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 8412553052910864777244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794139) (lf 12013649934) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 846754799969337358) (lf 7852433461) (lf 7852433461))) (node (node (lf 85231410240267290920763402) (lf 1008913530189774888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 9297942731852075089960) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 15972884590) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 6936714450018637217824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843104910) (lf 963886881576763476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 9297996781644673400884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 61029942616135) (lf 9445453616455050592264) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303956119745) (lf 127555966140476) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 6420178592157042720796) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1117018059967430756) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 8781532961585907662860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1135017067730141212) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 16577151002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 9445732842930482954254) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477275) (lf 1135014320024813612) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819341499) (lf 109962437984296) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490593) (lf 990899678147739716) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 7231970441589584003104) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910173) (lf 123158389456992) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 9298194943326812946490) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243881) (lf 8117450172732132589576) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 122060555403356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101716168319113) (lf 8264898035527627112476) (lf 101716168319113) (lf 101716168319113)) (node (lf 7852433477) (lf 846751500763291656) (lf 7852433477) (lf 7852433477)) (node (lf 1657395039200723052) (lf 8781713105571002810380) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 954862087250788484) (lf 1116999920173121560) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685058213) (lf 9150620974244193681436) (lf 12685058213) (lf 12685058213)) (node (lf 121510733455517) (lf 11006828580) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 10335338522) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230797) (lf 1144021519816441908) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 1008898683024703528) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162520101) (lf 1062970465587003443) (lf 59930162520101) (lf 59930162520101)) (node (lf 9408965512754617893054) (lf 8191345248612301635616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695649) (lf 116561655234644) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899561) (lf 8707908112678497615880) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195163) (lf 8117450201319434911804) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8707908145663846449220) (lf 1597573)) (node (lf 125905424130211) (lf 9150341748868272947224) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 9150593983432754987092) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925347) (lf 720652910891106316) (lf 1925347) (lf 1925347))) (node (node (lf 9887652997285959254020) (lf 3309935) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 7822203199355556839452) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167513) (lf 999897532962947084) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 8781388847497343172622) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 1026927928028200990) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 954849989938020382) (lf 2023591) (lf 2023591)) (node (lf 140202833862875) (lf 14898937907) (lf 140202833862875) (lf 140202833862875)) (node (lf 68726792364093) (lf 1153006175592693786) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 1135014321366990912) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 8486457131592242069548) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 7231763262812585050120) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926620958785) (lf 8117450188125295378468) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 8781713149551467921500) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 8265105198911463276568) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127556839309448) (lf 9372081014206750490710) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590573) (lf 127552744914956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1319055) (lf 3449251) (lf 1319055) (lf 1319055)) (node (lf 61026049777679) (lf 9371783744745506291740) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376087579) (lf 135799216062478) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 8191237152325639897102) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897410068490) (lf 1116999921246863400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 9150395800859894513704) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 17180917879) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 8191093047033168429088) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022470681) (lf 1117009268907638868) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 8707601867903835865096) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564758855778496) (lf 120959433146436) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 9597689991) (lf 3227993) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 7895918118056491204636) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 9298276032309361573990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452463) (lf 1071933684510670860) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147990675) (lf 3539327) (lf 12147990675) (lf 12147990675)) (node (lf 417811) (lf 9150539909450900865052) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 1112479278651703328) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034793) (lf 6051252716781923729434) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384569883) (lf 107214061568046) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 8265096200508301541416) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821409) (lf 1112516664463523908) (lf 17248821409) (lf 17248821409)) (node (lf 115457138711704186634616894) (lf 8781496943784004911136) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12953329823) (lf 1035953271707844708) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 990866690986786824) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195149) (lf 140752253354076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187370119) (lf 3375461) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044936279962468516) (lf 9150341751067296202780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134705007206597) (lf 999897532694511624) (lf 134705007206597) (lf 134705007206597)) (node (lf 958563) (lf 6936669404126758780942) (lf 958563) (lf 958563))) (node (node (lf 2080579607) (lf 878307490923020316) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 1144000075715706908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218653) (lf 1112496871106445348) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 129752707727386) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719763613) (lf 963877535123947578) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 1026913081534218280) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 1112519964609069148) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841377) (lf 9445723845626832846880) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1351843) (lf 6198808653873847435288) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151776) (lf 1117010368754810966) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 9445804897225986129928) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178785) (lf 8191345264005464424508) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3375401) (lf 1044942872669372484) (lf 548869)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1035953272043389028) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 7231817308207136849932) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 3408231) (lf 11342651529) (lf 11342651529)) (node (lf 12550791341) (lf 900814493943431196) (lf 12550791341) (lf 12550791341)) (node (lf 1761367) (lf 1153019920025387016) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6936696425724523053070) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 756691606333358110) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 13154803780) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 8117414153830718210074) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939724) (lf 1116999922454822970) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 1116985074618597416) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132963) (lf 1071978769118249054) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 107763145932836) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1062970465587003462) (lf 1597587)) (node (lf 125905692598437) (lf 837753101091291160) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 1117009263874408532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 90169349013516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961448981879698046982) (lf 3539313) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11611185293) (lf 9297942725255005323292) (lf 11611185293) (lf 11611185293)) (node (lf 6510256153) (lf 1112519959240359948) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 120955809267726) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 878296496611885096) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 9298194927933650157598) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 15570722920) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792886373586534460) (lf 9445723842328297963546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421577519247) (lf 123158725681248) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 9298185928430976794668) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074085041039229124) (lf 693629114103578632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002305) (lf 8191345250811324891172) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 8486529178191163850776) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1117015860944175200) (lf 1925339) (lf 1925339)) (node (lf 138554371768492) (lf 846753700457709580) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 87970460827784) (lf 3375485) (lf 87970460827784) (lf 87970460827784)) (node (lf 16040452263) (lf 9150449837458353291292) (lf 16040452263) (lf 16040452263)) (node (lf 16846135515) (lf 1112519959374577678) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 1044913185855422478) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402579759250) (lf 878307491996762156) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 837761897184313384) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 990895278289027123) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 10737991712) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 53330676293663) (lf 1035945575126450262) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 1135017069743407162) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365787996326) (lf 122054918258696) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3318163) (lf 140750642741316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 747680011046158471) (lf 3244381) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 57728185999369) (lf 9297870667660967264284) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 1466487) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983726) (lf 8781641047976964751372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295441541) (lf 109964250251288) (lf 14295441541) (lf 14295441541)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 846764694902824992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 8560009910810986151962) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813403) (lf 963877534721294388) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026805) (lf 8265105207707556298792) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772459235) (lf 120952453644339) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887615) (lf 8707745996286051516448) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863938201) (lf 126456924340326) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862567457) (lf 9371954901322555981888) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835916005) (lf 1152996279988043784) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162383) (lf 129757942218856) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 8560280149878373056580) (lf 548871)) (node (lf 55528357437477) (lf 9150296712871999160344) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 1117019164847833190) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 8559982881516640485388) (lf 16040960235) (lf 16040960235))) (node (node (lf 106507) (lf 3195245) (lf 106507) (lf 106507)) (node (lf 15772115107) (lf 8412490002516081475612) (lf 15772115107) (lf 15772115107)) (node (lf 122609976631447) (lf 9395658764) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 8560009904213916385294) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 1135014318951071772) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 900825489194090526) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 1466438) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019261) (lf 8191237158922709663770) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52229017165839) (lf 954870336271843392) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 630578719320277000) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 127554355527716) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1071978764487606342) (lf 872488965)) (node (lf 125905692565637) (lf 963880281621315608) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027664488512300269574) (lf 9372062998708729348180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 8707601870102859120652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 81605370723245044522893318) (lf 3473779) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218125) (lf 900822190524940316) (lf 15906218125) (lf 15906218125)) (node (lf 1549291054145634328) (lf 806234502782550030) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566517) (lf 130851414065166) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 109964250382376) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479582) (lf 16577822828) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 8781713113267584204826) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7010483411371519295630) (lf 136352865214584) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 9298276001523035996206) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074083391570215076) (lf 87970057289736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224751841) (lf 12617039932) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 9150620972045170425880) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 9372063005305799114848) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574767) (lf 8191237151226128269324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (node (lf 131403384938639) (lf 1035937875927810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967070875) (lf 10335182874) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8560289127390813863950) (lf 974951) (lf 974951))) (node (node (lf 981886983952621714) (lf 1035935128222482476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 963880282695057448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 135802839941188) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513899808129212) (lf 129753110380576) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10625756950164884652056) (lf 1144031966183538774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 1008908578629353530) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 140746616209416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 15838576710) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 10920940896786378424328) (lf 900812294920142876) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5704933445) (lf 12013600776) (lf 5704933445) (lf 5704933445)) (node (lf 70926084186217) (lf 8781650055176219508748) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 810733705035399300) (lf 1026927927625547800) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103916265447589) (lf 9298185919634883772444) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 1044933530578911264) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 8707601877799440515098) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 107214464221236) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504365) (lf 9150548923247225389096) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 999920075568562268) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106302) (lf 1044923081460072480) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12953329817) (lf 136352529055856) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744829) (lf 9298276011418640646208) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835915945) (lf 8707863076682223829000) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326223) (lf 140753327095916) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 8560289157077627813956) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 8412471985918548705304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459212463387459588) (lf 8265105231896812109908) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943843) (lf 87970325725196) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206980094170578948) (lf 3211631) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344107682) (lf 9297933718055750565916) (lf 128655344107682) (lf 128655344107682)) (node (lf 135254830145686) (lf 1112496869495832588) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056371) (lf 738668408912248846) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 109964250300446) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 1117002669354844190) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 14765416540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727329366109) (lf 990876586591436826) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915343) (lf 1035935129564659776) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 9297996777246626889772) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 5682236760618164142088) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 7231970443788607258660) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8707863122861712195676) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7896161310237346398232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 1035945569556414550) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314358828) (lf 9395814412) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95668115988614) (lf 3375481) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884109) (lf 837755300114546716) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376104027) (lf 9530433550) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 8560136005003482988558) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590831888008332066826) (lf 1026927928699289640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 6862999535715749363752) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 16577839214) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 7231862355198526914592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 9298023803242437673012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273252903) (lf 90169080578056) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124410592) (lf 129754989428796) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 7084261378811794538524) (lf 15503515783) (lf 15503515783)) (node (lf 1843401) (lf 1117019159479058534) (lf 1843401) (lf 1843401)) (node (lf 110621361578709332567834702) (lf 990868890010042380) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 1144024266984898588) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 846761400327438362) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 8781695092272004923406) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521691) (lf 1144021519279570988) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 1117002670025932840) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821469) (lf 999906881429028932) (lf 17248821469) (lf 17248821469)) (node (lf 70927023726687) (lf 846764695573987360) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805829785) (lf 1117015865977405536) (lf 10805829785) (lf 10805829785)) (node (lf 17114341567) (lf 1116994970223247418) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 8560172030501967134728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293449) (lf 127558113624156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10268778631) (lf 3318163) (lf 10268778631) (lf 10268778631)) (node (lf 128105521160357) (lf 8412471988117571960860) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510330785989) (lf 882803942382665736) (lf 121510330785989) (lf 121510330785989)) (node (lf 1657395039200723048) (lf 9445804899425009385484) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 954862087519223940) (lf 1135014318682636312) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 134702859460773) (lf 9298194926834138529820) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766813) (lf 16577232932) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 120956614574106) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 9150593959243499175976) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430971973) (lf 1062970470351863900) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 8560280130087163756576) (lf 2105473) (lf 2105473))) (node (node (lf 8265006124671624773784) (lf 1144050657881211000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194305118368) (lf 1008923977697722454) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474212521) (lf 8781695088973470040072) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244315) (lf 8560172059089269456956) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 8781713136357328388164) (lf 1204359)) (node (lf 99517413499043) (lf 8264925054926368129048) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 9298185950421209350228) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056427) (lf 8117288045344570212364) (lf 2056427) (lf 2056427))) (node (node (lf 11610988677) (lf 3408241) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723173) (lf 7895990175650529263644) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120967255) (lf 1044933529236733964) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 9445471634152094990350) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 107212987826206) (lf 10805780631) (lf 10805780631)) (node (lf 2023575) (lf 9298113863140357341214) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 14899634270) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419804) (lf 8191345245313766752282) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357615247) (lf 1144021520621748288) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 9150539918246993887276) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081079493) (lf 639585918575034376) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926084087873) (lf 8191237164420267802660) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8781713150650979549278) (lf 13221568645)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 1026943867859796064) (lf 876635) (lf 876635)) (node (lf 138554371817700) (lf 129751768203276) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10805682313) (lf 3473785) (lf 10805682313) (lf 10805682313)) (node (lf 61027123585039) (lf 900825489059872796) (lf 61027123585039) (lf 61027123585039)) (node (lf 8255135771) (lf 990890333842407438) (lf 8255135771) (lf 8255135771)) (node (lf 16980549861) (lf 8560172033800502018062) (lf 16980549861) (lf 16980549861))) (node (node (lf 120407194837147) (lf 1135014319756378152) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 9297969753449839362088) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 17181892736) (lf 6510338081) (lf 6510338081)) (node (lf 141304224522429) (lf 8560027928508030550048) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342749213) (lf 1135023667417153620) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 1116991671688364084) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 103363220307976) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157563659344150720) (lf 122058944790596) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 8264852999531353325596) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 1135043453861691504) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 1152998479011299340) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295670931) (lf 3309953) (lf 14295670931) (lf 14295670931)) (node (lf 1482931) (lf 9298113862040845713436) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 10737836064) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 87971265249306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477261) (lf 1144021519413788718) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325083) (lf 954855487496159272) (lf 12819325083) (lf 12819325083)) (node (lf 1153045214564941984) (lf 1062957276212330564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 882793492593016864) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15100813471) (lf 125357412712548) (lf 15100813471) (lf 15100813471)) (node (lf 12819226783) (lf 109964048597056) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 999873890375745544) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244301) (lf 127558247841886) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520453) (lf 3424613) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 9297915703657241051164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832804037) (lf 1062947927477813256) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 7231817309306648477710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 109964250284060) (lf 5838675991) (lf 5838675991)) (node (lf 466983) (lf 9298275991627431346204) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 12616958003) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816747) (lf 130852219371546) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861581) (lf 1008913531397734458) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328745918501) (lf 1044957171353976926) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841345) (lf 8560289137286418513952) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 6346382606463792283672) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119008) (lf 1144031966519083094) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1049465172316979368) (lf 78074720927756) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211553) (lf 8560280145480326545468) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p34404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec3fd4ac189462b028e2c40b0872449a8e1c4792383466c34f51bf91361f528dec0370aee1f128ddc40b085546e62a284e4a36f15240e84bdf88ae2f7a8dac11d00e546ce0c6853f236304740e740758352452a039c075000201ca8d7c43508b146b623890faa3570c5c1fb51a18816468428051a988fa11dc8c851a788fe468e20591a2a153042485451a58fc245840e951a3809210aa8d0c47d08ee464a8cfc52b0db2045424a519d83fa08e28cdc40f0c3a11228ccc61f2329465e102802aa32b187434f47f38fe6230c3fe518f8986463a8aec2cd22b9444e2619112a327464422450f98db243e28c8c6190c2e1a7a8c7c1810a09463619a83f6a31708e41798320a31306048b15187884a109c23d84830b221a7c8c2c4cd0c3211228c1c54309c546060138448a2ff133c0a5517d840a0a6239cc5550e7145ee3b28662a2f31adc3a851778a9e42da8b1c04322c545d6207869ea2e3186c8b85173898645628b8c2a7218945be0fe8290a237120488d516d867e0fda8b5c53909cd45a600c814ca2cf102c21b9126a2af010c0fe9156a2cb133c0a747e5905a1f928b1c2a70145458644d8800a2bf186c89cc29922720a52432c8c510c9457630d8662a2b7421427351598c3611228abc2a70465455626187650a9a14ba8a9c2cd0c3643128a8c16309cd453e0678752a29b186c14c514b819e45262678148a28f00bc04c51458db21b5429951438db21b54295514183fa00aa2e1c3110d36170a445c88b083144fe04b87db0fba230c46287f30fa204dc005806ea27b00bc037513b81e20e8c07a47f991361fe289cc1fd057144de0fe82988e731d94297472d8e5a1ce434f5135854a07f411b5133a2520262898c71d054605943199055013544be44a886aa25b0fc41fa8320a2570b94171802aa25341543195127809211fc21251258486410a891d0550c61225643b8894a2430d0c094511f888e14b288ec111092520ce36a83dd10651dc636a8770a2371bf43a551198de21b343bd864f0eb5445e70b815b1e91445618583070371444e2a7850490b321642205111867603ba84cc6d32131443e3ef806f0fa722d43e946ed8da61bb2447c8c5111d419e3699066906320c4175510d868e419a885c1611ded0d3e16c812d069d442616c834ea20f0c2c18381ae91a723544695105897a065c09b5103862e0ffa880d0f5013120ee462883aa1ff211444650fda0b21f6a87dc40321ef00dc87b8096a13317e484c50f988be125287bc41721eb1f944168842a1e7212445a87ea906b20d441b88d0904b235441250f1849a1712877c5870d3d43b60da82eaa1d71b4c2fa86e6a1a71b4c86950e98d2a1d3282fc3e10cc1205e134830320be201a3e5c7cb102d0bae16b82eaa1cf1b5437b876ca1c34384136480b914a202a45dc8bd1175439635f874ca1c71bdc3a550e19016229445f41b5902a22e20d8c1b1062e06d286fc1cf21bb1f7446287fea1b71b0c3a650d98f9620d286bc3d707fd43567908e6302a63dda454c6d30d7a0cec37347cd8f9a22a433f50618aca1712418c831102b232c40a48338e061dc212fc32505ae099412f906105d920663e688190605202641988bd1011221646a8884a1a71adc37348a3914a228a868c6f70d3d433e17086d50e061a7a17ec2df05f943367e187111f790d3616c834ca197221446a8806a1931bdc3b750c78c2a43160fe82928ea713240a4474f8ea61a0c3a750c38db2043422f8492a1831b4c35c8a3aa17f1a4c2d450bb8da642ea85ec6c10ea12d861f5830320be20ba2d8c6d316c116ae36b82510ada170a200c5ab0d0a16c21fec401060e0ff285dc3450d761baa85ccbe718961e6c627477f97d2317c3bf8c60a16f05ec85ac47f0a0542ce0d090b1819e0522857c6c50b4d42b61a18280a15704a40d28320a1530cfc0ec8128911721042f187c78f8e222a853d08b211a429644890a3916a20f2850c3410dd9427e0228426a13b0c0c40888bd1039426e3699099868a1bb251fca3f062e1dca84bc6830d2a121284ac10d0251424e3b285510cc6111c2954a3f8daa124c34a876c850709342e3427f84fe0c241414a3b868a1baa51cca39147628fc24c8a44a1230d1c3764b61868e1baa51eca3d16de2ddc24c8b60947b28f45b3849b16b928f624f84a516b528e651b8a3d093628e251bc49f094a28da847c6b90dc942362018577006610623e2c0990fbe1f1441e8418a11715dc3185089866a0fea843c7e1210b226c43450838806160401c8418a103118434f507f84a2093c330507d8d7e1a7a83dc03104ca01ba83cc615089141de3078448a0eb0abc32050738072100c20c82171082201643b8804a0e3132c34f506f8c1e1902836c4cf0891414e01a9053013141ae38e86348133023c04c506980aa01ba833c6b70dd1419604880aaa0c70cfc1ff484591862112830c3031026417e46a8818a0bb015c055452187c61bdc290505b8fb61f9e46187e6a0b3230c3f950578fea23143f45055912a21dc3f15053842a1f7c401c8b51005148636a85210f4a1dc2828c6d7049a0c82115c3dd0e060d8a10ec21d045600aa827c33f03de04a2826c6d50cba315e12a85c8970f2e1c62b85db17052e1e2e685d1170d412e2e68c10a09317342b08584a08f028415c5045821a124a821c5610b75086610c82250055) (ReplayFast.packedGroup 6 0x18fc8f4c7410e5e20f48f4869ea51b067c912528b808e08dc01280f0a51301249155287a3de451a92ac7e90fd647b441d87d324aa451a942c19701514a0e30a8640a503168c8d3527f8e6a1a7a93ec73b0c7d49ee3f49279a3da026a93bc04f00dd49d6385863ea4e7012c2d191baa4e31efc3de926f8dee1dd2936c3dd0e061dd2877c59321dd49ae3d1874ca21f443c04e480390061f7c04e526988be124a933cee5082d499625d813aa4c712dc272522d896e48b2930c84324bf1f9404b525d885e496e92c8416a4a715ec9295259908a20e292bc57b0831495601b9201041e1062929c4190b6a20e44228430a4a30f648ef524f8a2e493643a884aa497167c32286c1237549264239247a3da025a922c6c10e99490e42287cea48300cc91fd0a3244148f602080f6a47718c444890a3083148e63b2852a86c71c1c1b15237864248d60878113005548ce3f380a8a4631fe43f680a8a45f109436285a8a45b14dc272522b88d646ea914c48b0f9e2114217522790c61392705c1ff1c1548960b390b0a44700dc910c471082d237623d869e905320a446e521f887e139a46ac16711a9487600d8292a37b16442d2869e8e73133c39c51ad8eca1eea008d059097604dc008881ca24b16d421851058cb243ee44e884ca1ef00bc04b50ab806e105a825c04f0151410e08f81250641382e2c585bd0add206e451881a947f013c0364a37809e419246fc487085d235606780f09197131426385910d3d232602b88c5891610ba461c197113622f600580a8916b015c2174817805e205a459c2e11c15222e201888a9163042485548af811e43da456c08f235922ae20191bc914b023c87d47c588061f1244dc09322092206367912490ff1b5451f487b895628da36fc6cf208516ee36785ba882f100c20b441b8806106a20ac40308291066201841886a70b641a946cb8d961b7a3aec6cd0eb91d6636687588eb71b343ad4433880a10ca1a8c2d906a104f6049813c826b024c09a413b812604ea09cc093027110b6202842c8863101421848378b9e412a09bc093026d02b604880ac85d30b5c17442ed85ae0bb2053c091014d02be04880ae81530244054442f880a10ba04bc08f012d026e047809a813b023c04e4829906e20a2406c8371019214e45e88528fe322f43f8482d917a21fa082c82d0209005641680148fdf20b43f7481f918a207a260c87b098121de452888090df232c455486191962322413c8cb104d203e46a880e90bf21dc46f482b90ee20aa42ec89b10bd1f0e45a87c290b722d442e4849916a212222ec8c308b92076461881c8f83230c3e04857918621ba33fc8b30cfd2156458867e90a722b433f4851915e19fa260c8610981117642d845c8883215c220482190aa110240fc85308812076428844086072084181481b903e0c0a3f8c81d06051f2640d8302820b1fc408240158f9200523e1c7c300291f063e08014a0bb113c048905ca43700fc213510d8da6443288cc3cd223143c636b90f0a23b119488e50c98daa4322875c34521d5418636b9060a1231b4c848508f8da6423a850c6d3214128ee3698a3a85071b5c141476d8daa1db23bac6d50ee91dbe36a876e88d3103423446eb8da61baa373c6d30dcd1b9636986e48ee71b543b946e98da61ba22e2c6d70b89315e36b8c568b931b5c2e445c18dae17022e3c6d70b8d15be207856e8847102c2114429881610a2213c40b084d411636c904489231b6424844938db2124a24bc6d9092d10ae205842a8b871a442e150c78552431a860c5f52181427e205909ea43312d490bc46b0a0521d644d8874a42b0094144814c9dcb20ec3e847dd81321f744628ee48857012c23e85a5085547d63ab8c60907b131c8fa412f907a22d43f58855015204bc22052138ad200aa908c48b088210bc42988c5108d227643b889ca41f16242cc869e81ff011c11b40ab80ae024420287d10fd2211c036806f015202ac21780ff0796090440b47c5806e0a842c087c4a41b1bf414b405f80be01841904817a27a01b419788168bc316d42f0520b90220b0a865d0cb04d1482624e806ca24f102c89347d9905a1f62903c6dd180548160b58752a4071c74273520180aa44f28ffc11d0a8a074a13bc05523a508f613b8320846b08f400d8234a3fb1afc3a851fb866a47e619f80eea3ef118426a51f5898a1a7a8f9c0370f8947c6897863490470c0c41b8822a2f31eec8bc87bca37f011c8ce47f5918a1fd2400d1bf100145f619e83f69eb318748be4f078c0a180c2b285c89c931b843df44258816109270ccee11c3238140ab8e489dc33b840a981611e0d3b867ac815b1dc147be3e891ed918a1f728f5c22704fd47a62068448a3cf102c02584269ff73fd43888ffa84570b84115486990d2226c41f51e58986140a8f1c4a709d1470e3808770a27f00bc89f42c985920c82168c76705a2198a772c7d100d9382e28285030dfa1b048e1436385c20f6c1b14e019c02057c0aa81631c15387e16680b69c03387c0b2815d1c01387e70f81591dc947862a384e6a3bf0b841b151dd859a186c14944958db212528edc69f2322103c22451d985ce03d28ebc7dd118a47563e891d3823a01b28e8c61f0d3d473e15391cd83fa0a5a444c8bd1111472e1798232915722ac33f51c9808205b406780f6a38f02dc00f814e8ff7)) (q (ReplayFast.packedGroup 6 0x4f141f883f5088e1edc33086d5058e504ca048297017e50542b7883d05ca0b7ca0cc04701dd50560fb940f07ea0fc43db86d5017e08bc116941506420334077541585ca03ba05fc7b70daa07dc1f983f107ea0ae405f809f282a505e221831300ce44aaa0ac321019a4aeaa09d40f0f6e1b5426484c707e64f1426284c3088e110c2498313022e044441e8205052e15bc015822f2823027c15c540f888e1eac32f540d83ee0fd460c84c9098e0fcc9e286d7186a307422c92d18bda1baa82bc5bd0dd5226e9689057113530d68a68f5905c620f260ec65d0f6d30660fb84f30f624ffc51cca3910f6305e60b84a1093a307260bcc19094e30d243dc4a910f6128c60b540b8bd24182a04c443004a008400d811910114d9e02380f301e20b7c9b354078b7a20f2a02c4250b5d500ea0194051812177460854058bb6177c605540396aa2d5c2ec8b50a803122c71d53ff898a130c2484ed188963b429fec7db013148ce02792330fb54fee0c4852ca6ab4d543f0523fa47e1f7a9fcc15b097604da9fbd08709c94fd602b8430a7e7111c0a28298a7e30d7c1b0876ea7df00dc9c953eda10a13aa9f5c7570a3144a6894809ca7d3133c0d0852ca7cf0abc9f2c615052d4f8e43484e8a7c3112c245931ca7bf11c49eec41710d213929edc02f009e28dc054913d00da0f2c07e8241102d0bc609382f101dd4f660128296a7af189440e53d588e2138a9e9c055085d4f460ad93cf806e025a9e6c0cf06b2053251dc5f914754f2e87c831b0b892026015912b049e0c821f5c80907d51be637c86fb08914f2686090bb08514de601a857926f147ce20191f2a78f1bd488453c587a2477a9e1c6f10eb54f061be82eaa77f1b0c37e91df060e0f6486382fca77b4ef45ab8b530b9e2d429ded3bd0bba175c60353bd981e174460553bb8c1e190a9dcc6f70ee145ae25b916aa76f02440cb84bd26d202a29dad255146d4ece2618448a76300d49d7c2a101314dfe202937ea75b16d42f14015802a213a2f1c5e30f8e21329d5c3e30ee94ea623492bea74f447c29583e30edd4d069a090b0a74b130c29653a3888e19029d0c16b0992140a9cfc4470a054e762a69238a73701040c080a291bb120c46e5399899e4e5e0b690b0a72b00bc9c9c161012d4e463e98276a71f12d4281538da4661f3a9c5c15b09761392859c16721654e2636985fca57b191c32086f925794e1e3e187dea66f48b425b9336a70b1cec2ad85052707111c31f5381831602a29bfd1250c124d5a9bec73b0a014dee01793798c62415404c53778976207a9bac7e726b14dce26781b6a6e308b4079536f806648829b6c83b082d4dae3078662a6d31fbc42c51d5806647529a6c6c726994ab630d92aca6cf03341905365801a01ba9b1c03124514d860198471237221a420b535f8aca1a7a998c4cd26614d7626684cb26714d6e01c858108354d6602b844f01514d5e4248820a6ab42148dc5353a372218c4339059214604dc0028416a6a314fc0c7845300ae122c28b8879269f1fbc97c534d845a0bf297ec11d25f94b6621c92d8a6971c442a384eaa6930ca4365534790ae218a9a2c5050a061b0437c869e87bb1c0c1ee876ea6870624825534187b6053299fc8610e414cf642e884aa677134c26893398b1a167c34f5337a10a110299ad26325f24cce3f7886ca663187c224532f893210ba996c18b20954bf602792fca65712ec8dcc47123714ca601d847f234e03c407b86c7024e0bf2993c48b0a2d4c9608a8496a6471afc2d45321898641e298fc45110394c760a984bd031a145c43888730fea212409b800b085d4b16962809ca6370584457531988f24afa94fc1fd253d0b2616282c8a62f12740e7446588ca1252931c53b24c54c560b89313819e0532988d30d04ed48a613b8055089648a2987c4c30a014c363e891ed21ed123e247846884430884015530b831a12f409b530980c6019419053078096134c26891bd237544962269124a60b4afc22450cb8486432c44047f38976062c09b87f3039d475e02791d6a60711ec8de52318976062c9188136915f1014457506da32241b2980d1ef04ed4bfe0c480a8a5fb063c29f92f90fdb073c8b087eca5f71f3c3f392f988a6063c05452f780ae113c0c5815325eb02a482d8096a5e718243268630a5e31d042408506a5df183c83652ed84ca41a2975c33902514ba608e8a3ea5cf00dc2bb92e5a58a025a971c61b20d94b8629c84e2a5bf010405152dd855e028a96dc2050add4a8e35e92a2a5b3165490d52d789164b2296ac48b25a716d45fc48af88e222ba968c453032e02b2967c0cf01de086c01552cd81de1b2407852cb8ab61412964c44d0b6a10b2963c099258b43d420c52c38fd24b068f68098a57f184c95ec6110d3d47d636e91f4a57703bc07886c905f94ae610285aca56f1b7433685e4a56b10c415d85b30cc14ace4248866a5631f9442c52af907a1a7c3098448a55b0b3414c52ab88161122929c44d24a54aa6269836102994a9e2298a36a54b0124213528588a64a12951c33b0dd14a860688468a50f4a1c90040f9886243cc82e40f381f20064079529f855208da94ed14723de44f294dc29b01313b96017826524ae3b9489e419f833e02da94cc58d0b3e107441e8507252f18e4224529589a21a7a949d1ef01314a4616690c6a51f) (ReplayFast.packedGroup 6 0x300e02291ba97af014c40c4bd3889a10ba5e8c025003603d25e7c1fd04752f068ce82b8977f00cc9744bbd841a3e825ccc3d717312eee10884189767054c9e74b99867e0fea5cbc10d09292e4e18b830702512e462278ed0971f46040a647dd809e1f725c6c04701ea2e2e012823896a700fc8dd4b49889e22d25a3c19720952d1614e809c967f060c0794b3d87c61dca59dc31507fd2cde2498a38965b46f4594c04b23752c96a0d8b570ba62d4a591c04f271a01ba1dac2e105be0ed2583c09f1c7d0edea008e36845f1cdc72440ed82fa0eda073c0e717322e441b38b9681cf039c5c98373171d039e1b6837d171901fe583873f0e6e03b4073807f099250540f787bd0ece08ac11747dd805e1f72590c22b0cc52c361f987be845f08bc61a4b0781ce01fc0f787be960b099451e41078216041c015422f858e410a076c2e505be03b410cc17b08fe012407b40ed8d120b8407682cd05c6111c14b869b0622039c03f8219018a07bca0b87bf045e1cec2d74a53806601b2517c0370131086634482e101da0b341718447052e0c44182831305ca01fc2218a2f024609ec0338218945f0b7c8df807f01ce0b8c22382e1052e294c0f780c30f7e1cfc15c41b985be0b9491e40e780fe110c3698347145e06e40bd8123023e1bac582850901ce036c0158b0700ce111c16682d1186a0b841904b07888e16fc1638660960b111c3d1865f0bda1162165c2c705960c82556c73f0a110ed60be83f30e7e0ed2555c5a7055216b2518c5891461294e39d9382946316f496d4a2f8e6e1aec514c17b0a1101fe0bd807e944f20e420b4a258b0215e472848c3a0b21f9c22988c2941b15dc20c48d18ae20a221b8c58710790d4602780571b1d0a2601b92e4844b044401541b985c6081441e40ed817e30d203fc0bd00fd02fe22386d70daa199a03fc4c9017e01fc0dc836307e61cfc1dd80ed06e106e603f84c3099202fc88a8447052e009400d81fd06e24aea089c2a305423e1204fcfb7053a3e4203fc09f0986132405f811300fe28341a8407f8986132405f809f0226445400d8225229a0b1c03f827a82274454221836307b60a2415281b90636044c087827b00fe00aa04fc0bf0992130c221809f144a23441ed8289246a06e2468ca25013e02fc1a8873711a214221a8c4c90986110c1a881b9063e044c0878c35050a00aa468c0bf09e62342512c09f017e1324261844706e20d8c14b829505c6081416581b9063e20f4506c7370a12234635d81dd0f7d0dc626484c308860fcc39f83bb076e142416f86c907b606e418f8113021e465c41e409f899202fc223801b013e0a5c1b183f30e7e03b41dd409f86e202fc26184c9003623440dc9115013e0fcc39f8509063e0c4c22384590f7e1aec96892db1079281671685811ce1027e04f8371140a02fc26184c9003623440dc8115063e0c4c2238363229a4e1432e82b925b600f4025883d0e6e142435d85fd087a0dda1b8c0bf0986132400d88d103720c7c1898447045e283441e856506e2161c330828728220fcc39f83b501db03b42844371898602fc264801b11a206e418f8313098a131c1b8933914471164062843c86e30dc422c4a05898602fc264801b11a206e418f8313088e2814506883d0aca197a506c7370d8a1422502c0bf0986132400d88d103720c7c18d8313222a4e1450284f30e7e027c9b382b8814f013c0534a05888e197c26184c9222a14243db86bb20ae20f2468c3df07b6453240dc6bb0dd50dde1bb881b1462127c51a481b89461284601437797ee28bc2558bfc86e308bc210840086a30c641ef8c34865f0c14375425f80ae113c05740bf9832142424080be81f700f4045919c817f30640fb84c9098e0fcc9e283f107ea02fc9dd82af0552505461a82c708b2031407d92d1281d03ee13d84470c7e142422c841d282a0bf49dd829b0c4211ac26487770c92135c60e80fb04be0cbc1a886711142227c45d886106e21c9459b8b3f0de60ddc35187208e4b1aa49a4437197162cf45a486af070a1bcc390432f86e20cbc5298a0f1452288c1c2812d0e490cbe468832f177e2ef45868bb30ce21b3c12183c701fa0b6440d48d1865e0b5c4688c5f18ba2cb45ed86710d9e090c1e380fd10352346357838505d61c9c3e588d086e30cc41b886cb0d461aa45dd84ab14490dc645f88a30ce228141b88a2709562f3a502ca0d09562c8212fc62104be2adc5368ab90ce228144fec8bb1141097e310825f0ce2228444f88bb10c22aac5028a75095627f2555caab15fe0dcc37986af0e41281619886cb0d461aa4556425f95f228142558ae481f709ec223863f0a12107417e862108d6132426b85cb0b5a1a6c19080fb04be0d445828b0706e22be4584c5d715e52c1e59185d716512c165eb85d717a10dc6096872506ee0dc45e047259e064404702435197122c1c53d8b3b168e1bcc3578377025a0d4212fc4c909ae1c942ef85d5164a2bd45de8c5d17a604b41e383850d5e335c12f8da48e4b2d14582872514f2174c53e4725825a2c245c58b3d0de61abc1bb83518e4a0d44a0ec825118d2c262e98b7309562862582cb090ba62c125a2cb490ba62d12a0dc5df0baa303a880c0372202105aa0ac44728271b5c36a865ea81b015c0278dc2a813111c051801b052d02fe0fb940d281e306426484c707e6))) (q (q (ReplayFast.packedGroup 6 0x474a898c08f226106d619481b4a78f1e34a4048c9889e2322972c02f25c921ee08d887a85e300ec17853bf8622505a03fc55b00fd495e01c9256a70f00c492b445d880e117296dc2ad29914b462e69486a4cb00f4a10523d889e4fd28a7c3c928d94476152923ca2271aec9684a318c3a28c2875c39b277d382e1e493c68e73068439c48818ba222026b5c61527ed359e02284249a93187496d4d45821a43e2674c6171c15333636c911c98f71ae48754c75855a1d1ca6f4c698d3e0bdc11d413d827a0ab430a946118d104f6686813d18d3499468a413d99fe04f401b840301220b7416d8057089e1f043e193870fb61fac0a8809920ba02a414e82bb0312453c8638ccc8a9f00dc14e94d901310e2608481b6827b00dc201809105ba0b6416d8ce9071205642a78d49032e12f409e87f70f86013c0628c748a9f49941c481591a8e31a40a88ce905aa130c2a7911325e2140c39784790d3e103c990438985ba0b649e787db20b204ec25a81350312230c3f1882b0122100c9c3804f00ae33a493282d71a8a359c63d8d6b0a9e048c0bd81f70a0a0f943858388a1fb153c16c93210a5e08ac0bd88fa99d30b7416c94f319d2062c9e790fd026933a6201809129ba33a2a79c15302b2339aa78c73b0a0953be264816b0a0953b638585068c8b18543a38644a9b31f8c40294d8a9bf18543215265a44620e482c9265199e53b491188430fca4f3c0b2815127de135c2088cdf019e00ec09194df259a1214230814d06b233faa76d223080600dc04882dd05b620e43e0804f18d953ae25b8516a9d305849aad35527dd539e1ac93d9028d53960c4944ca4cb056c93254e3806e0b6c16b857b053a085aa70c6c70b4d4f460ad93d121fa4992a6fc03b02462352932c2dd05b24992a6ec057270f0b7416d8037270e4f3a82fd05f0cbd5136067944ca9b7153c2815429808e50a2a6cc2db05ae00d410b5197a156465c9e754d785764312a6ac0450145534e0b8914ea9a310dc90d54cf8aae1162a66c7af2219294e02a8a52a99713240bb8506a99318541aa82949167152c45954c78a7e122c2258516a98b0d1c37454c380520a4aa60d209085d52fe238922ca97b20e442187e70fb24f6aa5dc0d9005552e62778448a48349043ef54b788d64402a5ac04f25f152ce9518604a96312dc2735175881a45d2a20d4410fbd52be42187d904ed4bee02792fb23a552b69cd81810082033c26491c901e2141c3618339054e0bf2a55c6bb0dc9085695a87ce80d701ac0068214a953102c8ac5193881611dc2769192a94f10d42ce91e6a94b101425b844b103942ce26790b2a9471d5432f54a180aa2312a4fc4350b2a109aa4ec0550fb6211446243638c2a0a4a0a2c14506c550b60c784530a7612dca16549b819e053aa4cc4530151525e23590aaa92b10d489354938122015c9bf549188be124298fc4b7263d523e30486690c614d963ef87d326c952360248424a91710d4952547b87921bd41a688290eb506d6a3d81b50e4952260678146918b112c4624e198d561bcc31387209c03380470c5487848a193436f46a58d4a1774a42c3310d95520e35d8a3aa9031a8c2ef86caa8ff1abc175547d906a1c82a3dc6a905d151e636182fca8ef1ec41a09066a8eb1adc372547391a64f0aa38c3e10ee51d76378875ca467426c11c50f7a46643da9d7c037275e43d49ad541f8976507c87e809aa8df1cfc282546d8dea1d72986c02f009e4c34037546b8d7a51aa1f5c32b07d609a2a35c33b0dd551a619d86bd05f94ad622792b4a8cf0eb428354658e7a190aa31c7d300d551863a386429043428c410545f881a2e5aa2ec7a320cd516e22393cca8b31aec2d8542da85a145a43cc7ef10f1515e1d383fca64f12dc993545582c2026a177c03d05de09d41194185830a010a1ddc73f07e605f41dd545383061412a28c7450d3d51162619444a89f0bd411a544d86b2051a9e6c16f27992f5e0288bd6a897141428184490e8a1ccc23c9174a88b152c2974b4788a62d1a021c043288951260c2944780820aac05154458562028aa21c34304f551063e991b4a87f186c333543d80ae4492a1dc1fd28731114015538da71a01b2a1bc189023607da3a9c0cf244a13443a992cd090a03c21ddc2f5077550d61f281d0a5db00c49765433889a10c2882c44d220a10c2a18c5c10b8e1a4c7ac919b062a133c8ef542f8aca1702a16c8790fde02a2a15d24300e141a602a9069248644920cec00b026d034e069819d029150a617a8232a84f0a94862542582de01d2a11c17907e60eeaa10c27103f608caa0fc15b026d506e843809aa82316842c7869ea81f1c743049128a8030ea43a753fb86b20a525c7c4d306ba2e3a45ac44f11694fde15491cca78b165c15a906ea56b015c3f38845256a41929a7c8c900ae4d3c427537d80aa122c927842ea69312ec0ab8136a623058c29d84b724054b960af809ca4bf10e490d48b5908a1f9c02b88b50152121c9fd4ee5809e3b9291ec1fd06b20a5a218c0550861485e2c6859f107a14028dfd1d30fa247b441d8097082e465e0a89216a30300bc88ac161262121a620b886909c5415e08a84929da3139c738d25f10d939262a884589c5b4fdc04e4e0582b622b26d2c8672146105266bc4c30a9a4df261ac161183b4fdc04d47598de21d6260cc8c30fb5) (ReplayFast.packedGroup 6 0x4faaae2c18f26b1570e1eb8662a58300dc9605579908a55e2ae0c16f216156fe36b86d30c0556f616f82e3046556ee235930eab734174326923cab6f419c37486bb0a0d462e02395150042018c8c5555985be5562adac7d9147d56ce26488b2ab630e4c07755afa51a56b642287daab574f3422393faaa431ebc951468b8d021a2c36a9520ab530b841718298ab4f18242bb8669247554963899524aa87550c9b755a58b024292ad1c453103956863889524ab3f16bc300559d88824214274559b87360a5a12fc2bb04bd56663859594ab2f1824335862eab2b156428255938c1219a4317538d809e4e32a9dc2f52a755646012801b01ed563e3e887e927b55636aba87e887670b7c17083b29b7311c46dc553baa7650a2ac5c4c3116948fe91f809caa371604a8d9082aa4b19aca925589908e5282ac3c58123e556168a391ef147d560e23588d4a58f15c4963517f8da61b543de41a1834205a41ac917e81fb115402787db0fbe1f9c3e980a920ca03f403644d9811e210441c8843112a20743f2863509b20272ac0c847119155fe676814eaafb15c420d557b8fd6212446455798bfe16cc91e5577806e11c40b290f4a81f0594a07536d82b64c3240bc47122010f2e235936c81fb03f41e582bd102d550eaa18838aaeb47b441d9196a3c31c448f05573806e1404282846b02a243d2a7cc2f529f1530602a94c0a3a30a647ac91d0a61f152c9875209a51a015490455718a7e542298bc499262d55be0a981ceaadb111c2349190a96314eca58556b87e61eeaab4c1830a112ab60c18aaca1171824334908a941b00dc506556787e605a40fb5565881e07fc0154aeb8bba2baaab1c2550b8d5586264814eaabf1afc2d7555da2a636daaadc15325cd556619a8320aaaf4f8c8414cff88a233faaaac0d10909052e88e835902d2111c0a555538cba17f2aa8c2f301e5553e36c86d50a614d1e9a38518aa9b1c740ae84e6aa970a6c319544d82d25132aa4c24904f9551e1e983f8aa8b51e407950a58832429431a5543908a5282aa0c609263d54fe0c494d2a6171fd4985553d8d8a1212a9dc025283154e6304844d103954de304844d103d54d60ab84bb26c154ce12d9502aa630f5c3b94b8d80da01bc08d825b17194fb69f6883eaa5f352434f552d8302140a84acccd01ee03c419c9094aa5707fc2b7552985364e6aa93c0b50cc954963048632aa4703dc012823aa62705b498955218ea21ee2a2dd45b223950fe36a86d7059a50faa82c4b7298d049e0939504aa3f0eac11c551d800a41649a4551b9082546644a8636aa2f0f541d383f69e7f16042bb8f3eaa2b0b7c1718238aa270b9416f80f4aa2300149a4550f85be0b8c344869b0b4e08e2a86c03b024203340784275891610b2138c27504e20c82a85c16f029954262458516aa0f0424190550585e65062a81c1fd2a050b264229124828700ac06682c8821f043c0a15503854a50a2a80c1830a0553fe1529152a95b07f48628233046e1874a70535388e212ec0ab9352a39700f413a91ca979f0a945e74b3f85ea2cfaa33c4bb29fd01ae40287d300d547268e4816d09924e6ca3394ac87730ac417a817f077153fe0ab84e4a9fb07f4a7e4273856250a211ec273047953f61ac94fb854a0a42a04c8950c69145e0c684bd0a2d45a6155835902e650248b480a2a9f3033c0b7941899ff024c67f549b899e526aa7bc59b0d3d53d69a2844887b70f541fb414387b6050c0d9531589924c52a79c54704630f9c0e8405d80ba00f48954221846208827fec4bb02b6139a7bdc4470c853b860a8815f1dc201d47fe4f5d9eba05947bd54e788be121287ac09d21ea105aa71c16124c54f4631f84470a014a3622693d299ff12f440e4ce785be0b841dc4ccb85ca0b840a6454f821e0424a0c413d9e76056c76e4135826a04f4659438d8ae24a3a09ac135071a337a09acccb0a9e0ab409a438d99960ab467f815f0719200e30a863e8a9f02f49468d1519ce0e36665829b006e02643f1882b05b20b5c30a82a919fe33c41c688030e16153c31f528d855a332e09e8ccb196543f60fe813a9a8f1f8484294be999f16d4a194ccb817a332c67f8cdf02be333a673c1651a8e339a667c61511a21902665d0fd199615c466f8ccf19b313249e64ccba1fa15c49468cd919954a360b7861527f602d4a6c5251819e05bc02382f501ed43f666f86451a2a4f449f7816102de01d43f08d1d210a12dc29d84e70e16191a676c4d32529333e6768cce8a9f15c467f8d250a9e165c678413b852e4944149413585ba0b6401b8cff251a333c0ac80970fb6416409a813b031212d425e90fd1a394a3609584c9251953760d494d2a9b31854a7353d1999e4f4468a528da51a333a5e7c04705ea2f3aa64c6dd096544162da9104a92700740148232a90f1b1c17e54818d061a4c2d6546d8e7a4ee29c4c6d72711508632085ad0d7e190a66cccd90511351e0af81611a8d33b60a982889997332c9e88cec99b305840a98cd8900700dc14e880329c54ae630a82971ad64ae262dc5b50cda1d5c62d541f82c20a22a0bc44d29251d4e0b38752a81f0a8ca0753b5889e4ed29dbc453276d48c60ab9230a59f011c96747f382ae1fca98ec44b263900460498010a7ef056ca0f537d88964df29a7c44f269d4de61509378a4a700e492953f58066)) (q (ReplayFast.packedGroup 6 0x11fca6990b703b62352b59c189272d5ac62878fb2ad5f015c3b280f98cc6197c15d85b301f1003e22980910fce207400792f8aa731014a9c549b82b611540c580110fb64e4c0008005246106ae0d5835f293558ae2c3962aa6074c0c21256ad8d3216a2b55c65f20be470ab54c045293d5a9e25a8c1ca2670a84335860922655a9684794ab2345473615291ccad470a8c7f756a19f863f043378fc6ad3f4a8c077569d8dba19bc608569b82ca2d12b4cc03501315a5e3aa8514ad2b50f487dd0fb0cb319a42da8609089a1962b49c4bb0a6e065c927569187260a5a91fc037247d5a3e7798fbf032e3a8aa8fd51f046d044e1f0876e813f044c04f568d8d3a1252b45d6850efe5a26b429688ad0f5a2c3bf96852d0d5a2e3c087890ef62fbab44c79518c95a163cd87852d095a1e3c0877917d55a163c88c62abef00dcafb4a05ad0a2812afbd5f7013949861508f86883700dc930841aad0b15dc2bd8e2ea39311fc8e456838fbe428c911568180d2031aac7d5752b1d59fe2649574acfb13240b88502aba7538c0b0933510da0004a65c7e52725531e15594d486bb134c1ae524d918a4934a635329807e033c0b8847f2652574ca6552cb8e764b2ab3dc571180559e61f381d2acef0abc9dd566b807e486c21286c52cd559d60c49398a2ef130c8bb567382a259c602092dca5bf0adc96f566f806e100c04784bb2cdd54062a59500acdf20743ed964cacdb1854b35c61d0b5159a60d4852ea35b15548d6535f8996133422387652776190432f873526bd599e9b795cd8066013cae68842a2e7102c8b95665a352594ab31c73d2775579e26195e6acc3152c261874728a5597e2938662acbb4d74955565b805e02720b9c173008515b6128856d0b8959660c59358acaf026c3f187e1112a421490fd21f0c692d4e38e82a301361f8c3f08895210a139cb00843f08d62d4c31a55d38306033cae99314828707f40a1524f88a6122c9278b48810b043409484650b8a01f404282510055571e1a086b90f6a1ba28a0cfad053a3e1a0fdc0cf024e571cb2a9097007a017c8a080e902420c8413881fb047200ac3629174a283033cae39655212e4b348ba9140ab8f1a04ae356558d3a1a242424c4f8b4653425f3cbe72caa2f8c3c48c4eacab1e1c3cf8bf097cf1e6c3cc878117cd1846308856ea2671c44899565388164ecab28c6f50699593e28e8448ac9b056c04b564b809e062c9188005271952660279498ac931aec37456478fea04dab22c6890d3a0b7c172848501ed58be1328c6e82d705acb1756438c1e4eca5ebcbd7105d5906188830505020b8c16f85a3047158fe17182e1255958f63ba87b6ac77165431f563985364f92b1bc2ad27cb0b8c17093e4ac630c1418982df05ca58c2b1ac2a7145b0c4418782e305c20a4414b861b05a506f651681c5037a2b0a516ca2d038228029f3c2e305c24f9a040c47f0101558617082e52ac106e60c181b8a6e70c3c18982e105ca051c9b98ccaa6eb4dd43ed563385c60b94673c049005506e63a38ce6810306040dc407980f202048955631825203bab17c4c9199558b6078833901ed58ae2c992aeaa171ff40e7435d819e0d74a85560182c65802b14c6692261589e1519524a4d349a4283508b8d8e1a7a50fca1f0c9a2902164d5a721160004164888c86e3164c1b8562582a63c3244ec89d1099583e018960eac47034407b56218816060c8939299234d587e19f8128abef57dc3ef561d899e06a4296561ba66246f29e8c73b27a158660c6937cac2f185495556158696053ab09c44d091652843ab9611909621d428a54afa95e4dbab07c11d2249581e0189606ac1b033ca85560b8976055c8f0560980aa4dfe226937eac0f09948345605880a12dcaffd3572941565e01895fea867423492c8ccea8571c44acb45e38b6a19a413285790bc650ca892c05504ca50ac89250ffa24a43fc3185603866209a2b00c71d09d5489e0089226abff09dc15092928a3711343ab853d0916146aafec159168b00d45a24c45a1223112afdc01110c52d4e2b88b52abf3250c108894ca32b043424b48738722053228bc48b031a145c25e815510e221cc3fa8849232a04da44cc897113220ec424841900024492a10c40f088a5082afbd0a30835575e0b095d6827b058409e55f582a63c92a28c109257543a634390e89dc30584770489d913a195a399c73328a1567e36986d70d021a34acf521d8c2a4872af9c47901a203c2a91c2f52a452c965928c11181a175c5aa5523808e548aaf8c6c5090a1a642d651b787ce46daaf7cad10bb629baaf6c41708d6536aaf5d373029957a61d580f4a32f562c2a587db1072465a9a4c455271922f60c588bd2691548e20c84170ae211aca9155e78a9655d295cd2b90c81579606b814ca32b002c46248099012094c19048d18c8e3dec468850481db13240be835901da05343998745004a035c8ca8296a573185495c425f8312097aaf1d20d027557863d1852aab17152cac555df8d6e1d32a6dc4c302f6536aaeec71522d5576e2238506abb3114c9c648d182a2234295cc3590c861d0c95c51e58a964792aebc1531e4557560b088ac9dd33de40ad8ee8aba70e6c07b55d1899e4f32ae7d0ef274557363ec91d2ab974f3406792a92746134487755c98e521a7aae3c68f09094fae22a84bd032e) (q (ReplayFast.packedGroup 6 0x461e12482d2a13b4274160515b8d521c9499f88b8a17f185414a509fa13e4afc39a85930c8d427e32086430b26161cae44ff18e0e04ea7f7cf8b1fae09946e24feb8b0215e48074fe59192496484145178896145a7eec53f097a06342259509249a21c4005930a9fa71a0c85f4fc78d321a4c26a4f5390ca223c90f4f3f88223cfc7a98f809b4b11c46d284ea9f2b420c628883f087e456a628c0392b492cbe225960496172cac585864f165d2e0634c8685090927f6196879b13f92dfe2ea8b7e96f72dec6288b7d0b9e2e02628c5dd0bae31424fec9fd0d952dee2ef85d30bb22dea7a9cf531e8215ec7b34f538aee15e479b45ef8bde43c2758c64b1d613c063278eb18eb619dc46dc8a311b5373e1088f8e9a7b05fc96f4d3b862a0c1c13d4867855e4e6a400c40b26ba4c12028c051100203046e7480180a2030c7a9811d1a763f742a280b91d62219c7ca91091e021fce0ab87f3031600140e7880125d1219e02880b91d6201a469e8fc701863d4c103803125d21f3c3ea884510ba219c21a8feb2d4a09fc1328fee90cf34f47e3805101863d4c08e8d3b1fba1514a318fe51ace427c235847b090612bc24388671fa53fbe02880b91d62030c7a98d3b1fba151422b8fd316ee2dd42e9923c9a7f0ad42d1927308f6120c95e4d3d9a763f7402880c31ea6030405c8dcf2cce3ac269dc05101863d4ca318fe50302130cb71854b017203047e385031d62373c235803324cd34e69ae93a291ab05fca634303a6ba18ec955405191aa014405d8dce80a301447e383031fba518c7f288d50a96130c72180372aea1f447e982772dbd23567588e4328c63f941818fdd098601447e391971fa50c0e72180511f8e5a0c721830300a24f3c7e34303a8c63f940b08f5302b642cc7804051a8c63f9469d8d3f081601240288435084a109c23d96c880a35b947ee8e4328c63f947f580511ea642cc780815b11aa0c0c7f74b5384ca4c32181c0c51b9e3f4c05e8eb1261a1fec13285b51f2a3fc4181927291ab518c7f280c51b9e3facb5290b31e0212ec0ad808f0c423f4cb048ff111aa3e54132930d2db523567e994631fca03146e7802f0aa642cc780815b060602f4758930d089e235412d93d3283a121c43d9584860734fc69d94631fca0c0c7e980c51b9e102c20e847b0906464422484cd0d3e07fc2b785b32db61fee017924924790c0e024840b230d014e30792aa80a35b9472194631fca34ec69f80511fde014c0cdc049081610dca6884250d8a4d7423d930480a7390cb728fdd1b9e00bc9ca87df0fa609dc7e940519fd63f74a318d3d1a722d4c6e793950fc242148b087df0fa600bc0b08545023a4ba48e991b523fe073c029805104ce0f0440c8303105e1fec1f4819b0e3a3ff25a9c6211fba0584024840b086e2d4c7ca82a10a8a1094b35846b2d4e1122b73c6630cbe09542e24b53886e3f740b080490816518c7f28d3b1a7e151405d94d1084a3ac4362859108f61a7c5a984cd1f7211241ae86070c323c04a4d8ff0adcb518c7f296e38986469c23f840b2a024c3c95586bf0df218e43a556e18fca5932b6fc0bd1ea55b760249339084d5b6e05e8eb0adb3054cb6c5463a8c63f4ab6cc8c30fb62ecab6ac18d02a6437c5d95463a8c6390c0618f53017203047588dcf2d9f52d43f588492941518ea318f532d46373c9a796cead4700bc9145463a8c6122cb518fc72daa3f7429b844b109621d4a758189108e219446a846b245a056c0b28f01289a3ee246ac84f0fb2211c8f68049084a10dc6e78055005e01b4b26811b11aa3c02b6ac40b1a7634fc23f9127234e05ec2ac80c50a12140c21a8dcf0df21314b6d8feb00aa46f44278f950fb241eab51c08f0896101401b96d91fba05ec2ac96db108e47b441d9575013242ac20c84b5099211ac40f85090c465b54b5156dba9422324b678dceadb3488c41c884528c702f4a3156d7904a4f1ab6ac7471fdd5b4e45a844725695b462a58458a92f525c9d056cf81763ac2b66c2a12bed5a8e7dc829b053a5a8c7ca872f2d97185487e546391923ac2913c4d309a2483a433c055023a102c69d8d3f0062489c25a84cf099a3c0490781571fd61394132946310cd489e69d8d3f0892181c95f91910ace3fbc7f8869f2b2e113437f87051c8614cc98981891e0212ec0ab9226ad934cc4907541dad46540c7dc5387a4ee1f4441d9386a21305b48b149fd93fa19da41ac79506da0fa441a8e188e4f1bcc390941d22111c8e19b94788cf71c8c33d872696c31b3c195824316c15b1e16f8337064149be1f0926e97630e0c1ba8bb0ad8b07d41fb56858ab211625dcc48b177100562028055002a5282876c6a921da1c925dac36906fe0de45da477faa2e1dfcb428becad870c2418d8128ad0f027c719565188d6138ab20c5811f1d545e3aa9686a9b3012cb205421881650820eac1d52a2d305e15694d890f721ec60b5341819e4d029e3c3c92ca1119619893c68223044423240ab889e02aaa25c183289522ce26188b2a533102c94c513f812644fa9a2c44726894d9637f84488faf1f1c3eb5053a6ca414ab60c545183954760c5854508e212ec8dc93dd2a3a218a933d26725d107ee067934103f5437686e93cea24b00c489256bfa3ae4e52b5ec47b241d5aee3af865ead7345dc7d956b78fce5962b5ac4c90092) (ReplayFast.packedGroup 6 0x2acc5468ae894df29bc5694c0398122b3241bc3d5291107e67d883d51f6a0544a4481f8851720dc60341f9983e07cc1fe87b302a24c147da80e906723e640fc84450516028c00b801b1c650a2e0748c1f03e60ff43d9815103f2576c22283391f624d346018edd051638ca76ec1f307fa1ed490e80771a763c220fcc3391f6a4c1460f81f307fa1ecc3da8fb103f20a549a6863f1f6e2e4c5c380870c0a500c7c081551e5907e67da9305052a0ce40748fb5260a307c0f983fd0f663e642ab81f918070ce49a680e91f6a445460f81f307fa1ecc3da8fb10632087c1118f09243a50720fcc33901d205446018ff505360b9c14c81f90c4a3b740aa815d1e913b768398eed02c63b72839c58120e53e660a88e012bb644e493e8c43a69a190a60fc1511f620f549828fb501d20ce40f7948928c63804284939f226d306e60d84dd09be307a60dcc1b09c2310a776cf3b1dda05547cc4c0398064d34a6a541d85f6036407282df1c665594221844528be46fa7facff5283a3d840aa8f0c9feb3fd478181571ea9518e0f78339018204a2a0ec16302ba3b8a784d4030c0a3c229d4c62502ca0574701533f96ba13845bc5137a26e51e2982c33907a63eba0d9c1d907aa06ca567c1d9159d2a361ba8a8ca57b314c88a528ba2de521a939c15f02b23b8a933c4430a053ffe0ab8e7c95132a24558837515bd0e1e1c38fb69ff72b5c3bc8ad29eef1b4c36a87b69eb73d6c7fd8fb69eb71c5438990109e4355b43314f099e423d6c78481571ffd3c867908ee702ba3dda790c16302aa3c8253cd267161229e42e98a7a9613177c584526794fa2be42ea8af4981f190c7bd93a8959f0f546074a6f94de175c567521d80fa302a8dfc4690e121a7a88ac6d507ae556285ac0d92aca17127c2c3d30dae0954aac4c0f98aa06ba605c1f3025120de41b8c0f0bb230325c3c089209d2dfe2b88b8716fd302653785dd15a5301e6058c070ba6302262ad5eb028d2a3e5778ab506ea2a3a629c2511f092e1e2ee85d912752dfe49e89ef0bb627825bdcb7b170e31545bf8c529f6b0f447d8c3391f5f07bc1fb4f9589c2137c4db4f8584ae38ca7a1c163053e1c747ca4ef185461c74b2b4ea1951a2a5c26d8a8884430884a434e3381ca52ea123c24b048d237e46f93e8982b1b7460a4d038316230ca854d01805e5afa3b7c18f0a7612dc927465b888e14cc88f865b07c215443b7486da99621b2312c62524ce42d47d88d011f5a189406295d51e8534063128d01018a3d0a680cef11d42189401f840b216a3ec46818d011f5e38cc7c294d1086e109423595d3243a3eca7d7c0c10c493e167c28ef11d42189401f90b51f62340c6808161006a4e4c21b87e1084a421423595d31f66066c85a8fb11f6e4d2c7248fb89de302ec312c6251f5d36fe2a891ae8c4b36fc8df8e33005e42d47d891150c4a3eb46df91bf1c6600bc85a8fb11e8602f475080492516527c7da8faf089e4af47d990b31de2593425d815b0fb61f7c3f088450fa64214a608b4924e628fa95ec4531b7e013c8df8e33005e42d47d8808f29425814423884f0c0e47b43ec87ef013241ec832829b29ae3e12945cdbf1e8602f4750804f237e38cc01790b51f62023c945815b1de242cc7d984531f5e5284b028847109e181c8f687ef0132419414d94d72d0d4a2e6df91bf1c6600bc04b87db108a4a2c7d994a11f5d4a2e85a8fb1237e38cc6df802f012e1f8484287df0fa61f6c4228f43017a3a848598ef1097628fc7d7844f29822d24939c4a109c9487623d961aa3c712ec8f18ffca2d7150c3888ffc8ea71c448b546259b7e46fc71990b51f6249cc7a180bd1d423814778933f228e42d47d890b31f6612dc229829b1b7e013c2088403237e38cc017808f26de11c429b8839107e210c3f3881d210a1f64054906509c628fc0c482bb0c4a046c3a9921d1f6d49ce8df8e33216a57547d851bf81723a848df844f1f5d46fe7d780b91d42030c7a18dbf216a3ec408e934f2c963ecc77884cf22123e1401896b3271942d685a8e330186030405c8ea11e864c147d992bd1f5d42d685a9167251542d604a90b51f5a46fc75080c71f5e4af4b5c51bf9b7e02f47a19273237e3eca939c0bd1e8636fcb518faea16b36fc04a9273216a3d0a939c0bd24e54a2e7d680c501763d0c75094631f664d3c7d7527783125262939ce33006649cc99f941d1de149ce719803301320a6c9e781511d42525c7d9928b0f9e20e451f9277082e106408d825b08d615c41079272a5171f9c5a3928b2931525e7509463a32e3ebaa0ecea10fb61f7c3f390a3168e57b47d9533f8fbe428ca0e8559267d50763ef90a3292e4cfa9e9c03324514cfe9b78fb0a617063caec52c3806e4b0c97c50b59f5e00ccb5182771f661f4485a91ed272a3ec291cc44f16925abc243844724714c160608dbf237f3ebc85ad1bf1f5a152c26190b51c664b7e23f952ca16b46fc7d6854b098600bc13b87d123da025c0a890b4a37f01542a584c3006646fc02a80b91d424fd495fd58b0f9d46fe8df8e32a57b36fca50884f0fde4d645a3928b8312534c77851978986465a939d28b1f09499e0608e3281f3015c22780f8a49b1b9484786b70c7d46969ca8161234943ae37e90eb0e951c8e1118722848f091c01552498dfe1db290fc5812d9947fe01b81652589))))) (q (q (q (ReplayFast.packedGroup 6 0xbd406c80e50f5a0fbc0f980e9106e04f4363833902520224043807705f2180c5928d730406281621285ac8c8f517c32348378106036407286d307420e3c54d92a290330f5c3b846478816103c60785ae8c03028c06344df87ae1eac1ff442995b62b9426d8afa8497390c3888e3e827b03a404183a107460394051824b170e020c09e83a3074a0ce416f834f085207e426f92a315420d3ca018e3c89bf07e41f787b52806298471e44298672039404182f5069e092c5c38429027a191c1d083a3074a137c7158e53106e289226fc647027a020c17a8b8701ca10a40f788190c020ce406c834f049628145548aa10b020e841d183a509be18b45598e310a8e3012559c3a1071e2a6e1f78a9a9553191c04182f5027a28145c38339069e092c1d083a3074a38bc41bc83715432ba4a59483789be083c53848199c4a386c2c08e148c03328c6468581192d092e09e88190496030471c424b827a206412580b91c71092e0f79463018d04f609e8b871032191c04183a107460e3c19c80d9069e092c0f78a871566575c774434f83de3c22125cb8701ca10a404182f5027a2aa440c864707420e8c1c783a506720b7c543824b069e18147eb434f85be0ce404183a5071e0e8c1d08647170e2aa409e82f501ca10a40f78a870496206468d93bd0c020ffc1ea948911560d3a300cb87027a020c1d083ef2ab22524629424ba806056c0b081ef049600dc04c87df214618147c78f3f26b613845d3424b9eca3b8c41b8a60827b07bc5548b870c8e020c1d083a3071e0ce409e8aa101ca036417a84290496300c55a82a11f1e1804acf92611e663e1454793cf2b5655643f08eeb07de421425d91e100a1092e043824a956b0e8c60186051fcd2a8640c864701060bd47ec82a11f1504f60f78819010604f455082a105ea3e2a09ec1ef1032191c04183a107460e3c06c82f5027a2acea44960d159e111c05a8294827b058409e82a11dd12a8640c864701060e8c1c78f791542054c1ea94891e452a8640c864701060e841c78d7915412a4e0728a929553413c35e8b8701060ce4a3586e907de1eac043807705f217fa550c0e51526556254fc6d727122dec6b94a9b951e5562549c0d9151d07e660d81f8951f2a6c10082530521092e13d824b1535137e75084df151e2e9226fc4e109be2e6a538ca9f1526137c26d8a70953f2d8c5bc84dd14fd2a76b06835d25292a6e1009439052d2a4e99f8a74951f13745d042f981060be406c80e5071e0e9416f86d72ab2094454494390e1245d46294a89888600aa530c60520a217ea483c08305f20364072838f074a0ce416f8203232a46fa40cc083074203a41d283a32bb60e3c9ec881901060e8c1d289070a9641142319268920f206419c8907063207cc2ab83fe920f2064074808307460e9448383d70f5a152c8e18506920f020c17c8083074a0e8c0748a612bb60e841c7833905be241c072820314d70f4c14a4203881e0b7caac805f040600aa530c81914ab07cc9754907907a46fa40cc08307460e9407485088c8f020c1d283a10c8d087e86a821f1c1e0584773421f843e43521dec3ff07a64b6a1a7d6251ec1087e0ab815b1c45086e6c68e3d04ca389a0fccaef15b2136c57140838672020c18a8fae810b0f1c1a74083843e172ca35821f01c203640fc80850b960ce413e90ad010601ec046821b05150bee483802a851723fc0154085843e03840fc8339010a0ef4a43408583f2038410f8a790b960ce404282fd0d0a1712042c1f901c2087ca018a790516087c2e580d91f620c6498291151f6a03a419c881903e6487417d80e506720b7ca0e9565005216ac0428f2090331edc603428b83f2038410f833928f20ef440c80e50b9642b403d808d216a0a2a40cc1f901c2087c19c9479077a2e1ca0143bd8b9608a48308a78843f087c1de8fb106320b7c603912d067204a40448458877b07cc3d983fc843f087c88a83bd209e048c3db83fc843f0ce45448fb1063244547da80e905be1af4a34821f0dd244b4094807728390ef619c8a89269a03840fc8fb107aa0ef498291151f6a03a40f983fd0eee1ed45478819153a29545548aa515421ac45498a6b290a22dc469875d0a16144c8ca8a9e90330ce407483bd269a2a3c54d8ab514c22bc456c8aed183e206453b82231a7602345664a9b867203a41de934d151e1aac54d8af9156e298c57e8819152629ea40cc6f305b2206254dc33901d20ef49a68a8f0d560ce476e8b0115262a041208331290a22fc405826d00d204a2549c223010e34ea547cabb16062a9c56f8aef15f62bfc37a86b10c9e1d6c46c88bb290a29fc094808d15a92a2655980e103f24c1488a8fb5151e15c47768a9b151207cc1fe86470eee2a4c54b8afb0c522c1a549ca930c5a2c1e8b78b0695272a645498edd8c9e4464546c62711b7236c3394a8981d22a242848a8d1e5a136c7c084a51dba2a527c0c62d217e3f62796c4a51dba2bfa784c08702513bb676e8eed152e2a645428a950ef25b5c4638e1915253bb685f916f2d0d2a3e54786249dbb45bca344a8f81c207e49828fb506724a2c5474a9b95362a9c1ba8a82983f1a9c3568afe9813177ca424ab39566301e0f783fc903309043668331290a22dc41288d310320d4c0c9875c956703045594ae98f6a1812559c2df1f620c6489692ea951b) (ReplayFast.packedGroup 6 0x4c54261852d2202324406180b9035d03961888207060a09ec148869b0d121a7418985cb2c5e0d342d485ad0c7a18ec20583bd2816107437584951a1e28f41e280510dba2e0c5b780e50916197cb278d1e878b31bc18283130aba154467081291a3e04742458a12877b172c344869b0b521884188830504f60b8416f832f164a170c3248b3916822d545ac8b570d5e1bcc1b9878d0cea1c841d1c861113d0cbe344832e869f17143758b24869b0c44103830504f6172c34d868906220c1437585c516f50b8e0f483f685234f9417182e1145a0a4414b8445069a341c0599632869b0d346488d2d2b0e0a84648834d817228b217cc69b0d120b8c16f8233046a012c2d342c3806e569a14ac53b29d509b624a8530810715c418883051a4e15e42bb8cf31a0e53441408082827b32d4187831305c20b9406180a119c231549968cd081cb34cc2da8d0e81b30ca487640838096545203ed63f145901de2cf880080c3413c091808305ea020c03e8077106e04f436383a1074a039406c8061222a1eda072c40f088a04aa06cc13d06720364072802b0ad203a403e86c7069e02245028077106e020c1d287b7257a180a03ec08305ea01f2101d66d05290236384917480fb0ce409e80d901ca03a403b86c701060e841c783a505be0ffc18c83d30c8e01f4b368a6a80fb116403e8439005615a496d85ae80ef289409e86c701060e841d2833905ea01dc605808d087610dc200408d8c8610ec21b85670b5901de04182f501ca01dc0f980e9027a1b1c19c83ff07a602342b29405067201dc0f983bd010504ae20586430b5d023604681f301d220dc09e808307420e8c1c783a50c062c9436382f50256080c7ac85a884073decb06821f0367576ca30412ba9aa34f4200408d80ee20dc04183a3074a0ce40f98b8707fe0f5c0288ffb15a902161e983fe80ef07cc074883701060e841c787770f5a01dc1a68085011a1384512812b0dae06cc5988ba3173e2e545ce84650792192ca3988b683670e841c783a50c5634bc1368f7b2c1a3352095ca2500ee0d3404684e1010a1eb404183ef0eee07cc074883707420e3c1b29559047e295403482030c5609b40958b4303662f2a095c2c30d4630bc0958e0b1846209c7c288d722322eaa161c6f30e421c9c46683c9117630bc2328b6484db055c0ad8e171a7a3d3a101cb31173e06ce23283310bbe4382095c3c90c96382c41493c2811b02143d6808307de1ddc074838f074a0d9419c82df011a2f34618812b16c64144612864b28f504ae0418365074a07cc0748777069a02341c78bcd0f5a30c41018807106e30b404283ef06720cc42ef812900d209b411f82432ab21b5c612408d810a1eb404183ef0eee07cc41b838f074a0ce40958bdb17ba02341618b4a811b020c1d2838f02560ce40468bc682571eb404183ef106e0e940958c650366556436c849b187906ce04183a1071e2a4a095c085069a1eb404183ef0eee07cc1b2812b116e51ec41b8083074a193c32581b30a9a2ebc7c28c5c836704f404183a5067206cc5d68b8504520924043827a83670b7c7c29051166904ae41288d3120d02161a680770f5a1ddc074883701060e3c1d28365078a0be445b882511a602142708c63120e2f62042cc2b17921bd4705914f010a04ac28581b316390f1662f84e1184d0be61a68077010603a41d2833905f20f142708b5f011a2fd21e2cb89011a304a17cc083074a07cc07483c5069a01dc3d683ef0eee0ce409494850bae203c2708bf505f23082407c7ad01060fbc3bb81f301d20e942a68c28878b1a9c3518c28869b1eb404183ef0eee03a441b83a107460e3c1d283650672203c1a68afd12160f14551947b0caa2bcc36b8c532ab10f16041836507461ddc19c83a5071e0e8441b80e90f5a203c1a68af915fa2becb6b88b70d463e141e28a7b011a2b421e2cb0929090d3619c808306ca0e941c783a3074220dc07487770f5a203c1a68a95152e2a6435186f307920f1445b88d30eb644643258a831f0a2a421e2ca95181229a40468a86869b0f1419c808306ca0e941c783a3074220dc07487770f5a203c4638b03069a22dc5428a7f011a2b521a6c6f507922094469834d0eb62a9c3258f8515ed231e379862b0e42307c3518adc878b0ce40418365074a0e3c1d183a1106e03a43bb87ad101e233446388cf1176209445183c504b629b454286f308ca0d345528f8514f22a02542c7ad01060fbc3bb81f301d220dc1d183a515fe153456f4a8188ca18ac57a8b010c9619ca536ca9508ca2a5a1e2c8c7104a0ce40418365074a0e3c1d183a1106e03a43bb87ad101e0f14512c33903e63c22407ca85156e2aec55e8ab1157218ac3788c1f0e42233445d846514da023455743c5a78e2a021a6c3c506990b0e2ef83310a9a22dc45f880f10160b0c5d48f8517aa090c136806918150b0e3278241079a0b0a483c083074a0d941e486f5010a382c8a7875b0256142c0d98b0b16563e143258b268a9b020c1d283390d4e3024a4285d71826316409482f980fa0be2101c6f5104a234c0428e0b229e080c58f408d811a302a101c12b0a1606ca03bc07701060bd43d683ef03e603a409e86c707420e8c1d283392bb61534094946104061a342d491c50b5d080e04183a50746576c06c80e5027a1b1c19c82df040620f448340778106)) (q (ReplayFast.packedGroup 6 0xdbc4b1494386d20d9c4a141c5838a070c4c94b9da41a45d25cdc99d12e60d9c4c44ad98c122b6491d49bd936e26f45cac40d0956127c4748b9713692e3635f85a6971309949c34b858616440a5c1d34f1cad11f699e84ae88ef130c205847d08ee2bc25b7c53f0a2d2d9628080eb0a092d8e079955501dd2d7e2c785a10b46165c55594de81af0b9406b941096b317045abc25520c2197a5aac3150b8a417a5a5c40f242515ae2e285c70ad61dac3314a9781ea2a5ca3444ff876213fa444d4a12b6a213a36fc08722410c062b0888910a60c0436f4b438dee1adc3d1874a89ff13fc9224759860e0c2405a8a9905a6142c324875896830f4c59cc1ef22d90bbe0fe82a505dd2cd637e8750824f472c01281269663133cb344b2b88c21212593c6fd21d6534c86d4b1f902a0bb258ec79507d12c2e31e91fc961313fc85e4723875a1c8a0f2c1e522d92c1e2ef8b03841a06d2580c33507420fda570c4a115c12bfe98480b6864f0c9ca3f4afd825a070476f4afb83de418a57bc33507420fe21edd10707b5095632f82550cc52bd62d1864095e700d414e809895e34cc48e04aef8ada1714207802a95d3183c32f4adf88f212048ed4add8b3a2f3a56dd0111fd63e7256cc5772c812b5689193b0959f00fc2124a938a0e576c2218a92957b11c443448cba34e42dc21588ca83671d1c0d94abba34e241c8de48c7898e1be428341b3a8c2231c0d94ab98e162ad255bc4830e912ad617a82a528452ace6238c490f222f82558c55b28dd2aa655492ca955f0fcc8d64aa986e24e12553d42f17f12a9687d92d6954712d4aca4a93952618fa44ec5b5113a333a550c2ad28c12a6e23b883d29e92a661858307036d2a5eaf480f095271314b154a918e7a0ab49dd4a87a6ba014a542c44500520f44541c3d305312a0694d864294ff0e6414b4a6d888a103c206859b0bd25aec34f4a6b8d821212398c7290e6a45d21b1c7310e8645d2162c4b70e224b82100c201058a0d8a534c315060e0a0252ac0370e8e518431f829b258d14962929056848b091432a86de946b183c92646758c1219d2515c7550cc52896af18642944305b4b384a05867a092413d4837849220dc14049fd809646f46344271ac8e1fa2066d503019a09c24d1c61f06b64732483c0d1008e060c17a847901ed235e2658448919f12ec2a18ed0918f111c978931890b305fc8b1424f849e0b4a413c037104d20de18382d290531c749b7847127d9209e95a93fc904b15c493e480f8092527a400c4fb09ea13fc8d04727a7624f6a37ac03525264bb2374c6090cd243fa354c2a1228d1a4623e91928ceb19a49bc4647809e41ea31dc435084d180e01b815b09764f722e1c71d1da115a62d18bce8a9b559434f44e18122568a0a1c04702850fee1e887b3072a0fea21cc7a327710fbe1ef9236878f0f7ca8342258d76531208bc11704490ef6235967a86a703c407a82f5030d0d3e21f853727a90d3629e961285f3182459742d58e163b42148c4fb0909097627c84848413182422a8858835f4ad43ed413d88e2487a098c2a11839020e82d949880bb1b74337848b1871005600a8c6f01063384687805d1a0e0c3c18982e105ca030405d8c91196a00dc97b805719a204c462a87e902a2491a041c015018a31ba00ac01519e60b840418d6b1a59040660c80988107005467980470106324402e862100d2005467981010b9606bc670813d1a1e0174683803300d2005463382d5017a156465a93bf2aea02aa0d7c05d1a1e01540418c911a0e00cc0d796a323a6345c68f95e70fa106be02a8033002a33cc16f93ef02c21f7c14488a50fa615c42358b8c827b345c68388ad02a25912080c311060a0a04a874083802a33cc05c963480bb005467994a700ba5364182831105020be414d8d2d010631bc693804b05c20a9c1528c91020252a48af82cd277d040669986090cd24dea02ec01519e6529c693840b0d361a24188830500ba534421b8a2d044e0d3a00ac1010fd2343c00a80bb196a015c09880c519c104068f6829105365a640808c908263113c17082e525f202a4b2c8cd10312459468f410181820052072d5172d162fca00acd0f027a03946938311040e0c1413d8c6f0d120c3c348831305be005468f84590aa2154c37483ff19c204a4783811d0c9228cc5108a3514561aa44fe4015835e341c189869d092a31bc09e80310622081c182827b18ce0b5417082df29422ee4225848b1096268c5e28b4f10ea09741308209002a449c68b8537096e53ac28a83c70262040437a87c9104e0d4a0d7c3130d3a1254637813d00620c44103830504f60b7c0d78d1f29422ee42458847169e20ec5dd41af827a06bcb688d16835f31bc02a803105220a6c1f7413d81ca349c637803105220a6c34483050d3a0c4c21a8d0f1a0e125402a813d0be61ba41a683bd118a347c0d783c51a2e0fbe9b7847110861f6488091d31922030c67043c58986578498743bd8d120c14374884710764dbc8418d171a5a185493e434d8aba154467093d31a3d04f6189869d01ca349c24a84351a1e31bc018829108ae31bc02a8d0705360d3468f94a10896211c427883b0fb21fbc1de846b2156324405c813c877b21ec036434d98de0c1418981af147221ec09480c31922561405e8cb4835f341c344830f0d3a0c4c170846b090a) (q (ReplayFast.packedGroup 6 0xcfc5cf844500525a445ee8b7f067d2f76222802904dd2e7e1d083a707522e3e028801d004e03bc07b81f3044a2fca541c3a5211125361e995c28a2f102c8058f6920363fe428b8f1487c3189c4a6433f803a009c1fe833f28ae0e841c883e123f20ffa1f0c44500522a0a19fc44500520f841fe8335067e1114014801d004e56c414b4b7f803a009c0f780ee96ab1114a61462d93be18b44f8451f96fe2e7a17bc40f081600a400e84010b4e0bdc11943e1810a0a4a17fc395052d09be1c7829683cf04b478141d9888a07640f3863e84d709bc17f826a83cf07642058d0b1a0e147c1f0825b00a211142078029003a47a41b181e7132a26645aa8f870472436c37b92a3184d2d5610382111806258a4d3d5f9041a083c4b541e78816341c685836307fa103c22291e900a230241a0833503cd0ade22280292a8e0a620ecc40b1a16341c5aa8fc1088a00a420690ef03b218f490641d980a2147c5aa840b1f822f640ec8d071a16103487784450c8626b44d395c7171d07662058d0716aa3f04685840d21de164c02884450886103c00e80270be6190c5f98b8f13de27c43bc89f307ae433c57b898512de0dcc7d682b7074e38d4485814d1de6054c09680ef1e8a076448f4b8f80a2111420581f507fa515c7a282b7171e38d4779815317ea243a5ecc98d0be62f5228fcb5500a2102c1f2851f1f822f645ee4c058be626c25eec51f088a18fa5eccbd50be626c43ca89ac97932f542f989ac9107007401380f48a3f0144205851f11060b7c3618d0b22ea1bdc1f28bdc950b0eb4acd48839106102c6838d0b06c5220e2058d071f5a147c0288445081e102c6028d0b23d2079e2058fbd081a150c535801d081a009c07a80f7172e079c4eb89bd0bd7126c4e14521a1663bca1f0c5eb07c2147e35b86d3088a103c205801d081a009c83392a3221a0c148f4848501e90f865ec85eb0a422f245aa862100a21114207840b081a308c542904d07c219042fe93b9050e1c8c441879d0f36275428f89c9093609744dd488393c227a44c389710ac20c8c1b386b311052a160288bd9150a2f72611cbd9150a01445ee85eb0c7a2f242c98445081e00a42068c07a19e0a5a5ecca85125a17ac0288999180e303c5ec4c07950a17ac49689990a4201441f093b9180e266c607c34520cd301e205840d0f32264c28f89910936263c12ec6c104b917ae5428bc900a217ac6118bd48bd72a140288c0f125914865428521125a014422280292b520a646038c290bd624ec3cd893c98530144607c93f0f2a24ea2f5c6d3088a103c37e91e92bbd14865e48445081e00a4ad48299180e148436985f518464a3c37e95de8a43301c222802905322a145e48051081e1034290899b184e08ac41990cf27e217ac4cc86c10f32263c4c9851f181d309e5ec89988a432f24542805117ba301c22280290532014411593f10cc217ac2f889ad0886102c3cd879f13ae3eb429092251809308e22285f50c7d307e7d68c0587ce3d12542c4450052307c19e8c05150a0ab461045eb888a19842f5863e984311143214a85983e0cf42228029150a0fe41ca83a9052d307e6108941183e014449d878128ee24f2610cc21183e1b541eb83f906c60ea49f24c21983e01441868305060e0d041b1893d07fa24ec3c08799128224d42a993b8983f014449f893b0f1a1dec3c9893d128224d41a081f509bd220e2c188830f960baa607c49b132130262228029180b551c60283f8980f111401482ad052530161e8829897932d545ddc40b1f812e9e28f849096ab172c222924d081601446038d070b962e9c5dd840f16aa2f545ec8363180a2e948788b7f179226525d2c9e90bb227725aac5cb08160144603866d1f8a2d545d38bbb081e3024184833d0b8a2e944f44b55888a103c5aa4c098816341c6048050980f01442e58ba71776103c4f390f10b8a0c441848315180e2dfc5e4899918130ffc1fc836303ea2fca5ddcc231842307c02885cb174e308c61085d70b6611142058c090ba6341c607899b13c2417c330833d07f209245dd822704f930260288c2318421b744f74ba7888a504c60445d7974e175c4f74c218b96301c6108341133217544964c238b9611149268c22984b17342e8893a98472f2460fc5cf0b9a27ba5e4c3e500a2307c5e44c21868a301a5e4c5cb081610344f78bd513c22f6431e8d071a162f2260fc6dd00a1306e36a86f722e9136e26d89049833450471a4c138816353c2da8d64981f102c7e285b51f75302e35c85ac9813103c2e0840b1a9e35746b285b50cda279a2ebc5d71275301e22290d30dce1ae431f4c05888a103c8f486f721c9300e02890db28d21bdc5ec4bf9927608444b74bd597aa27c44f7879113312fce5f989d713b21e344ea4bf58f1a24325f9cbf313e21e644fa4bf38f261e3c4f749a7934e26c43c989ac97bb2f644f9878513dd2f6e4b4878b12e92f665ec87890f3627da5ecc99f0f02266a5eacbcd133a1e344cd4bcd8f361e544fa4bcb8f36275a5e4d4210dee50425e3c18f25e92f1612d9428977711141b1864291ff241422b88fe977343ccb2c41c5838a246c0e68914975f1f6c5d6c7e7108a56e25d5c05725852ea68798a36974f174c2ea893c974b177c49c45c9849a17225d1c39f052d2e864b1837312ed2e7e4ef89370bbe27824a1c943128e) (ReplayFast.packedGroup 6 0xb9e867898883b70b9c02881db08ae26c2112c01d004e0894b2482b722210b9e17380510f2a115c4d642e783b6014215bc40b081a13ec486420f85360a5a0ecc39f0f2104b60ec812d041e054400e802701ee089407741e7804e0544221814d1312276457e892283b7076c4f8879f13b1076e3ca879713a90766951812d856e01445ea82e711c20764482820f056e014409682ed0e9d04b616f86c31836009c0a88443029a1114014801d03ce267c4bb8783132613e407883230672264c0a882fd22c6102c09681f124e6386c0aa8e06825b102c7818e45025a054c48a81db1ea9079e16f86c31836009c0a88443029a102c00e8785068e262c27c80f105da079c47e892491c3083c0a882b700a2007401380f701de351448184f911c2264424f89929207083c0a8801d004e03dc1d5c6c10816103424241e786d6079a173c20f02a20adc028801d004e266c1d582e709f203dc028820f056e266c1d584f903b224140a8801d004e240c07849058d861bf41cd874a92070eac0a884430816009c0a6898706d60bb4781812d124223f60ed8c1e85db1114014832285cf102c2068a6b03b21d3c107844500520b9c37e82ed06470eb414b42ed82a2007401380f685cf07641078151003a009c3a486c301ed083e15b805105ce0bb4107832317aa13f41d58051056e0b9c176820f06462f5427e88e18f3a1e6c4ea43ab8756275a3bccbd500a10ebe207840b29c10e7e1d7879f0f12276a191c051041e0c8c17682e7081605ec60f43238ef2083c02882e7073e0c8c4818795056e0764207840b00520074a8f86b91792169a3bcc20f00a20e7c19189030f2a2e7a191c2ed05ce0c8c3bc818328d11de6191820f05da0b9c0ec80510ef2238427e86c321c60d1a3bcc445005229fa191c2b700a20c8c5ea8323041e0bb4173805109fa1a5e1d58bcb13a90eae3cf879d13dd0d1e1a389db0f0a275a1a3c79d0f1627da191c323068e0b9c17684fd041e014460783aa875f27cc3c589d4875724ec3cf8934873f1b4c176840f081a1ccc1829066868f0c8c35b82e705da13f41a38571041e0764028840b073e1a5c67d874b0762269a1cfc6b70da6103c205840d0e6645d45a186fd17b608447cb836712fe1e2c4c54323868e0e7c4b989b10646426449f4323841e0c8c0ec8051081608447d083ab1f1e17b44f889eb0cd6432a1d5c0510cde27c21cfc347041e0bb41738051073e1e54205896f06fa08440c18f96873f083c0288795174d0d1e10782ed05ce07640288347081e102c27e839f2abe27443ce89e0873f23f44e8879f13bd0d1e1078051068e278c3ca89de868f014420581d908020adc10788fd179a2f22107c2b703b20144207840b073e083c2d784010d7e2f62107c2b7132a0e7c17682e7056e0764028840b13320eac4ce8bd50c4e3e841d7892d0422083c4b18347128d0ebe15b8c0321350eae222840f0052103427e89930f0e1e644cf899b0d6e2d0c8678778873f0b9c014801d073e0eac48283af076208ea1d5c3ab120b0adc1cf805117aa24149518bdc920b00a400e88a924650eae17682e7056e076402884fd132626643c38799133e2d0c4cd439f85da0b9c15b81d900a20e7c1d584fd0d7e1d2c4c986f70f23267c3c3899887570adc0ec805117b226742058fc30e26103c7fb85a70d721b744cd439f85ce0e7c1d882b703b20144205899917b25a821cfc2e7056e11141cf83ab073247321d5c051005200741198c7b17a90e7e222839f23990bb617382ed088a0adc1d5890513390eae15b81d900a2102c5fa83ab0802265456d87111f850eae205805103b22fd45d18f5b056e1e4447e8995180624b4108820f0755300e2fc898c8757251c1d5896297eb2fd43c8c0510e161e425fac05103b2102c7ad870b088a00a45fa8a7f875629fa5fac2b71332076420596a117bb0144014801d17b226342fc823885db0bb4205805103b243325d3cb9f12752e8e7d087111f392e7e84c89ac952f10345d342ed888a0bb4173890583b21d3c1d8802917450bb617688e091f31b1c2d748e180a21e4615b8bd485db0b9c3c888e112060bb41a3c3ab28d10bb64818973064623e44b981d911fa278c3598051081624fc1088fa1120a0d1c37689b105da17b440989f113d622143358880920b102c2068905121b1aec2424905803a009c54b48fd881e102c47e490383b2103c20589030d7230142d3490380520074951823911f342644d848e18f220764205895511c223e44f189f10c523f0a47cc029003a31ec951823291c30b9c0ec840f081623e447088fd8d7216ba47cc445005229fca3448e18f22278c4aa81d9081625cc1098fa10c5227c23c8c2e703b21114014874f0d6e1d2437e877987620a5a283c40b1f850b9e15b81d900a223f42838779121a0b9c3cb878b121e244435b86f70e910b9e17388f90ef24a8c48642e7920a007401382e701de1de448682b711fa0144a66890f0f2a242a3bcc2b711fa1de40284507856e23f40288507121a1de63cd890a8a0f0adc47e80510a0e24143cf890a8a0f0adc47e8507299a238427c890108861034adb830b092a1274481450780a2110c00e8027121e141c3c8890d044a5a7a19fc9ef13e61de44f842b7867e07a415b4b7f8f0627ba15bcb7f067e007401381ef01de0cd415b83d107f10ade19a82b716ff)))) (q (q (ReplayFast.packedGroup 6 0xf0c1bf865513561754758437f83aa26bc04289b103da1ed44c687a913660f0c378892f135a0cac3bb837f163a20bc46991190eb62564325890313550dfe4d6892f010a26c40ea89af03da1ed44c687a913661bc41e183fb12ca172c3bb836506fe51a44a4822d0bfe240c443895887f70cac357837d10622c72042c1d5135e26b422280290f5e01445f989b30f1226340fa8341010a0fec14c41d5925e26b4014801d0db6177c0ea8605135221cc4d886a500a21e6c3c0898d136607d41eb8a8312ca08e46e746a5935a1ddc3d286a51366195445b8881135521ce4d489ad0bbe1e3423286270d6b22fc451867883ab24bc4d688730d6a07544c688a10f6622ec23289b090e726b402881ed0f0226c44d9875d8d7e1d6600a8c1a83ab26b449785df0886103401387770d6a26340fa87b30f5a26c44d98465116e234c88c895907a6154424889a5166a25243ae8917016a1d640d896c503aa21ca3aec3cf0a261d7259ac62b0cf11ad63bb892f066226b42ef840f081a005435a89b10d7e1e944d983c30e06230486c83e918061cc434f872b06ca1afc5fa896517462cd44a4836912f1300e4d684450dae504cadf8d8b0c9626aa5fac3650d7e0d9c1bc8979129218f459a47038d961a9c12e89a08d6b0f9419886db135a103c206870b08ca26dc3dc88b91182205486c890512f21c0c8678acf0d8a25944d0837d0d690a46205840d0d8a0a425f9c6b717bb306c5edc30528b917c620785f097b30b7c361869e97ab056476f494586f225122f5c5eb13792f3637b86b724d5266e54f83ab11d11a5e4c88499131d0e7e34b899313361e644cc41d983b20e7c4c944a591d626f4a2f84a48bd7275c24c89ca894b12942f54bcb803a009c8fd4b7f861a0c641fb478796fe1e1c3c089d696ff2dfc4ea425d8816103412e4b998f4e2e625e4c96f041a2542490c7810f32276a32ac40f15ee1702327c64f124227ca327c64f0caa279a5d8c31d06221cc25d3c9d3093e271a546d45f093e1f344e280e90422259a491c50b0a2214344918a8d13992206442864b11011b26205840d0d9212125d2c9bf0c4e26ea5d1c22d11f12e8617d890e973f1114621863e83e707cc8314b9b8486580a17bc3a705ed2e5601b92c485ef111432182f6971f175c49c89e70bbe27a2486c90d17352cee58f821112de189c4b94b1f927e189c49d4af7888a0074011802715b70954577865e934f17cc46b495583da1ddc20789a70c4e27844b581b50b9643c44aa49a7881e25bc4f781b50b9643c44d342fb80520074011802705f6189c48548f9881e102c47c4acf881e103416f908a921b24345d049b78da61b543dc49b592aa27bc4d3c95513ce173c4ef4955974a17342e989e08beb17d44aa45c9881e17222f8c24d0be2171247ac30b06360a02475c9bd11d612a425389d691d723b43e688f491d326d447589a711d126d64da89a7094226da4dac9c3094e26d2558ca9f14d72ac453589c30956272a558c8ed11ea127c4754a9f888610342488115892a04542974a8d881a415a53fc6af0d4625c2535c4a30942275a4d3c49d093223b24c4c3d91ad525a634f89a30c49258e4eb80d912d1076e0ed81ed13390b5e0f682d713f12556222840f0816235c35c82270c86169a1f0c62d12aa0f844a8462d8c5a18ac31489e292b70efc41a494783da1ddc4d7897912ca0dcc06c49278a1e273a490c64d13d92456325895a921b0df41b68960920b0cac1df836d1639240e2e581ed0eee103c62b85e70c9226a4546875a91fb0efc1b683e891c3277c2ea89dc91af103c2058c0a910f0f34780487d888e4e9a409c1bb1dc102361eb808c83b314d40ec47cd894a2e523c8c17d15611ad635a82ea8efb103446b47798da62a7a345c37f176117be3c496888b0b112cab845258986540227dc0370831137e21b8ace87ff118c29241ed8e1607b2055c02f015503f601780fc87db113cb5743d586122cea076c16b01d90f46032918a868f055ca8e433f8da61a2a19cc4052a6d0c960b194f285fb103c2f741ed80a207b45f9845703da26bc028878d135907b6192845703d9084e4d389371252084c49341ed85ae26cc17e834103da137a192c1ed05fa0d0402882d709be0c9217ec1db00a20bf40ed8457131908960cb8ede83db076c0f68051044a0bf64c98793133108960f681db05fa089416b899f152e26440f8898f093a23920f6c2fd067207b41128027003a07cc078433985fa0b5c221840d06720c5c18783d707aa0f4404683ed13b6262c492852f0d7a124c4ba89cf06e65ac219cc2fd06820fe4222802906720a5c1c98445005209bc5c7433985fa0d041fc83a715ee2e3a192c9f30f26276a17ec2fd0ef10c8e113840085fb07d45f9805085d3007401381e901dd0236222844306320f4404642d785ae01443aa82e9067d0bb60fa83fe85d31e043bd89f485af014417682fd044a0ba4951832312e61ad485095c70b960b5c4d8432380a20bf411282e90d5a1dec17690a12b8e172c4d682d7a13217b416b42e9937e1dec4dd42d780a20b5c4f189f112e624fc4f583250422192c4408b1f110d0b5e366877b0de225bc4ef893b13ce0b5c19282110ac20c8ca2f89c908b61f34409887d05d21c4c2c2432388d6220a17ec2fd0ef61df44ea42fd93e21e1c4ec42ed83b601444ce877b1331) (ReplayFast.packedGroup 6 0x1eb40f98a9703da27344fa84a311ed09be176826f11d50de600e802706f20e3a137c08d07ae1114014801d004e07bc59c83f9094a09bc07b44a583de111404683d716720fe4014969087f300740138b01074e03da1fbd0cf05310e7e479862711dd0bb6046820f0f5607b44df834107ae0bb457d839e86ff102c1bf43c9879226fc48784dd13b10f267ca84db12010eae7eb86691fb50e7e47b84a713b102361b3808c871f007401380f5071e4632046c08d00c10e4e18591aa86f717cc31f42d791c224da046c08d041e0b5c3db837b153e23a21c7c01d004e44ea1bdc6d305ae1114221840b003a009c0448b87087a0c4c37091750e120e3c1c980f6811b0dec046808917262ce2046c20f06f60b5c3db8341003a009ca8980f50d7a02341fb437b803a009c0f7837983d203c21b1c40f136a43c428f420f8276018422b820f0d820bfe20684a5137a23ac4eb8499172e272a107c2ff0276018422b84450886103c014801d081a009c1b1836922fe1bdc8678c1b05160c4c182849506f610ec5358379023604a407b80c3017a075c235852d073e083c880439f98d6322c64c8c9d006622221bdc40d06261254205837a86c70bfc09d806108ae102c3d38a9f06c60dee21e808914d50de653580e3094a17aa1b1c13b00c210ec1b1845705fe1e9c54f8a6b170e2e4c1bd916c86c704ec030845705fe1e9c54f81ef14d50bfe09d806108ae01441bc875905fe04ec030845700a20e7c1bc86c10e8a499c0f48b9911d50bfe09d806108ae01441cf8363088a00a43a7940105fd0766207840b171904eea3b86b717ba04ec028836703b104ee09d86d3081e10341b5c0150e5904ee1fc87af0eee0d8c5a1813b22f21bbc1d586250886009c2ff814d0d6e1164222899b0b62172c2f6865f079217d4339836b0c96143234bc69713250dae4cf836b131519ce4cc836b130917d64cb836b130514367ed815d1dfd0f2648888fb12160f2448443ab8d6e0fe43d78459147604ec1d5836316862a7c2d385ff0a1a0384474450d86c61114014850d052d04ee35b836307f21ebc22c85a70bfe1b4c00e872b0bea0a2c18286eb0bf2545409d850d0426172467c413b8d6e0d8c1fc87af08b2169c39585f5003a0c1437585f92a2a10ec18986d30516110c0138ccb257604a40618bc1027519562f980608bf700a400e82391782084c2e48e2887930f2475843f986c62d0c02883670bf50d8e1b1836788ae01821b1c3670dee0d8c5ed85f486c7195402883670daa0e7c1eb801506c60ff40f48bcb07f119561b386d50ca90d9e339872906ce00542fa43678ce6116439d8443081a0da41b3843b153e0eac29580150e620c7c8278b3686cf19cc5d8873d06ce195600a873086cf19541b4845908861b6418691430d4a2e3c6c0836703ba2dfa352c08b050119ce02883790bf601422d3c40f081617cc2d345ff85c21bf42fa45fba8ee076209dc445005204ea2fac6d30d6e45d22e4c94312ee25144b04511881e102caaf450d803a0ec40508bc089fb2fe44ef43fb88861d8429543af926a24cc287891286ff10041d7949286fb0c3c04641d583aa27d21bdc40f081a0c4c18f872c86f31e1c4fb892113e50da61cf87bd00a10d9e1a289db124e24921a2c3451236143448c43458a22144c4e14343927a0364494432d88862a7c2954327963e24da17ec9d1123a2bf44c042ed85da076a145c40f081a2f62122c0872885089e205840d2a7907564f7862b12a504368268292810b1afc60d406188b202140ea89af044e0914196833306522634473896501d201844d0810d09362692122c9af135a26cc3c08051068a09144c681f50f660cf44d886a30de21b2c45b88b911a6218488c895907a60fdc1b287210c5625245808391128d09164d789ad13661e04028834507ca1ee438188b71182221486c82fd06ca0c9c4bc82e10dfa09141a18964848b0c9c4bc86fd06ca26cc2228029003a008c013837b06f20a2c4a484fd050e2c2c33189591352172412289aa868726b44d78345081e1034361833728f21a7c114831f06322984695432786ce0da44b2872312910bf61e1878107d1089e4d6808503aa26bc1a282fd0eee1e943d689b1131a1a8c19686cb11722054113833706862594473837d064d0d1620785cb0ba643c44d54227935a02140ea89af088a103c1138087068a43c485689ab0492174c33089590c9a3fa21a2c9ad010a07544d782fd0f4a26c43d6898d0d460cb43bb85cb0d9622e440a83450d6a1884315894917464f044b24345935e1a8c19685cb0d9622fc45183451359089e0ea89af135a021417e87ad131a0cb43d289b10d461ddc1bf89a1044e172c36588bf11460fec1a2c9a90c4e0d121fdc1d5135e26b404282fd0f4a26c435187ad131a0cb43bb85cb0d96230486c840f081a1b1486788fd12f1089e4d886a3135a1114207840b21e226ac2e986cb116e22fc442887707f626a436290af0b5a089c32143fb881e43c44d5862725a241244ac82072a910dfe47384a9135d0d164d685cb0bf61724324867285fb01443cd898d03ea0cf486b41d583aa26cc3d481ed17e626c20eac085068a07544d887af20cd075604282fd135a26ac325870b03da1dec2fa87b51352263431385cd0786236c9e14085935a24bc0ea89af010a26c40f687770f6a1ea44c689b30de2)) (q (ReplayFast.packedGroup 6 0x13f425286e1136e04240818367029e00548ba86ef081a2e5c0f38697081e1eec86785cb0eee066433c889f114e218486c823f093211c423a871f13b108fe4df890512f5066611f89ba829f023410781db06ce1eec27e84a50dc226dc206801522ea1d8424888e9081e083c04681db09fa1294370840d06ce1eec8678109088a091431f89b70886102c2428b6528960bf47db410386ce083c49f8245126e1aac0818913011a24b449d810909fa076c25286e1088a18fc3bb8443081e102c20680610f7617b486782ed127224ac49986cf0ac20b64379836d1f6e3864466885308b624c4a2984848207042427e820f011a076c25286e1088a091431f89b70886103c205840d0312053c1b387bb219e066424882b7020624fc49583af12620db46c2848528963eda15bc2b706ce053c046898f1326079c25088e482070cac15b81030332103c107808d03b613f425286e1081a0d9c3dd90cf00c217b408489b70eee00548ba86ef05ce0b6418d836d060223f4355947c86030f04122820f011a076c3bb89d10602277218dc3c1041e02340ed877713d62764180c1c716c10b9e1e08103088a0914107863f011a076c3bb897f1306071c2878d8316c10ade27e820f011a076c252840d0332124420786e106ce1eec8678245139226444e68933138a25f41e0832b10690666046820f03b60d9c3dd818909fa129437089b70886103429681938ec212541899174829f0adc0a7820f011a076c25287a9081a064c2a88490832711d423784710212129427e85cb048a083c04681db0eee27244e689c5139e1b3437880610e3e17b446689c70c960c020a7c2b708d6062408484fd041e02340ed84a50dc21114122863f136e1ddc221840f081a009c03087bb0a0217b4867814f08e235dc6ba8f2322ea1d842489037132224cc4e38193031a06645b042b788e211ac0c48367090e04241078445048a18fc22185010a5a409c24590368213083c20682b7172e079c18d8ba500c2115c0848627139208fe24c89d48213083c04681db09fa129437189b708160adc0f384430636018422b850102120224094801d03c659143dd86e122ea1d8c190823f0376160419385cb0eee267417383ea86370adc0f3840d172e0c6a084c2b703ce10345cb810906370d9c12289b9138a12644e841e789fa083c04681db094a1b84221840b081a121407183670a0904261e18581041e02340ed84fd094a1b844db831322ea0adc084831b062e10345cb82450886103c014801d174a104c03084570f760fec28090cf20860e040f3853b01c208e42388fa71f4648a479d41e7804e110c0a7820f08ca079a1c0c40f041e02340ed84fd094a1b8420687bb219e110c28082b7048a00a400e8db904720bd4070853b0792079c6e88381077d0f0e15b808900c10ade10784fd011a076c25286e1136e103415b8491092a0c4c8ba87610aa21eea15bc327094a13f412285fb077e0adc12183c30c4e17d44ee43c3894a13f42fa89e6877f091404689990c4e265215bc5fb064e083c04681db09fa12943708245081e103415b83c3077e17ac31389e5219e2602193c245041e0c9a15bc2450bf60e7c12282b7138a1284030845713a10ade25284fd0b96083c04681db0eee160431383eb139207340e4849d13aa14ec15b8ba48bf70914107808d03b613f425286e10b961ddc4ce893f11ee278c4e685fb05ce1604250849d07d627644df81c9056e243a173c40f081a0f0c1df82e713f117ee107893f094a13f412189eb0beb17b403045eb881e10341e183bf13e6433c4c2453b848a083c5d042d785ae30944f385db127113f60308445048a083c31f808d03b6110c207840b00520074206843d094a115c060946b0f7608e426d846b0d76433c24282fd0a0a060cb4391010bf5136e252946b0816018421e8089110509161228655094b083c04682fb85f6076a1dcc93b1736279a17ec08d041e2432122c20f011a076c12288d705f70184171c4570f7d0916030820f011a076c22b87bf0d722d7c2d341ed803a009c13780ee811b083c25281ed06ce018417187b707ae0234235844308160074013826f09b61a0c36285eb01de2f2c6a281ef01125b0c854843d0a5a05243ba82450536440459c839107720bec17e84658c4e27544c28afd123d0ee61b285cb0886009c0a4801d01de046c28284450c7e07b43db877708ca09ec1dc8e251cca39b429d896288cb19242e58a7f03da1ddc014801d004608e4aa98343016e17d427e86711142227c45d886108ca1c8437989868beb3d047d28fa91b7a3bbc74d8b912c9509160f78029003a008c11d82450c02554c05b45eb888a083c04684db0d8a18fc1b3826f094a07b417187b707ae00a426e81e9088a5a4459c85298726143687c8a6a89bb07a400e83a7014245f45e044db841e02341b384a503da0b8c3db86d50886102c20684850a0a038c00a91750ec2124453542e386ce023410784430816103435d834106fa1214282818305c512961b3808d041e11142218029003a276425289f50d760d044f880612c92444ca4187ab0dd609bc4f5893f153e27e4295865f0be625cc11c89230c96278c1088faa894b083c1b389d9081a136c4e68b970949136e1b3820f093e2762252c4ab11ed0bb62068529092109be22181f381d61414364408d841e02341eb82ed04de) (q (ReplayFast.packedGroup 6 0x2cec1eb84dd13c224dc4e88a8d03d908360308457010a27a44e9840d174e12ac5cb88f083e756b48a341e785be110c17f819903e50756046840b06c64072042c085041a018422b826f05fd021610682df0b660234096840b010a079c39e8731061a3574a3c859703aa1c8c2fe420d810a08a41b3820d011a04b439d873d05c61cc4148917e85c7102c173429183d22dfa114c20d045202140308445081e102c00e80270c7e0a4416c808901ea1b1455542d9881610f40304291888a18fc030808d025a00740138593052203d422b87bf074e0df40f24291888a18fc0718291011a04b43df81e9074e14a215bc02f221d08a66108085811a102c0428fc2841b021408141e7841a172c03082290bae06d604591ea82070184046812d0886102c00e802701ee03bc22b80890206357c6b081990a0a1efc80881ef21523d9c0a485451e26055c47f4103811a04b4221840b081a0364a78848481b3111436086c50c7d02160da8621020602340968777010a27bc4a88ba312de079c2eb82b70a2203644f8896f06ca0e14823890a856f16cc31081b5010a27bc08189511746079c2eb896f011a04b43bb8725117e202c10383b88447115c3db41e780c2102c2fb8322810b06d4030840b010a17dc15b4085836a16cc030808d088a102c11180850eba197c17481e708ae0b8c6b182d885d3018422b8369153e0ea41e98b3914d502160da86210446040c0308953025602144ab864b08ae0b8c4a581990f99089e095808508ae0da2111c1b50c420184207840b044616bc362845705fd088e0da810300c2088c4a9949308ae252c13787cc84470184046812d0886115c3db87bf07ae088c1f983a70a0a089c1fc4223811a04b403084570f6e1efc1eb862117462ce417483930a1a0e3a0dac5b3041a06d417e82230bfa076a111c3e10c420184046812d0116088c69d82b908ae030c18dd17d0f7d088e1f0822307c21884030808d025a007401384570f6e1efc1eb84dd167203ba17ec061011a102c685801505f90c06030840b056d0bf622b82d985fe0666046812d081610343608199090906d616c81b485cf595417f42e3811a111420594131ac90b66046812d081e102c2068d0b06d506d62d9820d036a081c122c08d025a110c205802707c2091416c83670f7e0e9c1f9814d0a0a3d94788900f02ae2e8216cc061011a0b64096424587c20184046812d048a0b661c882e2848b17f4030808b088a00a417d8a05053106d61b2820d0b660184222802907c209147c785fd011606d419b839704f6092414c41b5811a04b43bb81b4848b0f841b2820d020616cc046812d0eee09142fe8223036b25544fa81b512e509161f082b100c2023420590071ca2091412d808b250e375a122c01d2269040e14d810303aa09143168268848b040c14d81d5048a09a60468506848b0a6c222802904d20914170829684d30a6c0468445081600a400e823b1a160976906828a848b0234096840f081610346858f870e5a090e14f8624841b16cc4da41db811a2eea0eac4450c81040e14d844503aa190c0ea810304b60a6c046812d08160074206872903b6175cade85971aba50420edc08d025a1cf4394829b088a102c20694212c7243bc042830d2826359467e9479041a2f24325897483b30a6c22280292b35075614d808d0816076c0ec81d51f85076614d81db13de040c12d81d9292604ac2d9808d088a102c01480850cbe27dc3258d65241a2b3a0edc29b0206096c1bf81d90b36524c103812b05b2090c046812d0eee0cc41348807101a221446086cb0cfa1a9c35185bb03b6021412289bb0c962702122c0e904ba2ac20edc29b088a103c014840d13e2192c60389f883b30b640818243011a04b43bb840f081614442d788f90d420914a4288bf10160764046840b2c060a7c7e141d9848a076c0ec42458536023420581d5177a25c20edc08d025a1ddc583948512e622fc4518b3483b30234096877713de2c0c4b7412b881e102c00e86892b7a16ba081c29b00c20234222840f08160074173810303b2076c3448d5b025617dcade41db85ce0184046840b03b617dc7e041db82060b9c046812d0eee076c12288f90685091649d81d9127e18ac0ed8fb7011a102c6b0829b048a524a0edc08d081624ec0ec893f0c56358414d837f00c204b4207840d07060dd4494892b0d8e23e48678a6d03b625020ecc29b0b6601840468445081600a400e81d90a221afc2fb95bd1276021432f89410c9635945ce410385ce0a6c030808d025a11142058643020617dc6ad8d5d0e61040e222829b0c8658e449d85b3011a04b4222840b010a1cc432f810312810bb6046812d0e7a102c6a08d430e610b9e14d82d90453172c046812d088a103c205840d0bae190ca1086bf0e7a08a4173941315ee1cc43d390cf0b923502173c08d025a2ec42e5806118261cc418286a485b3172c14d806108160dfc15bc08b087909164d18ace838b10341768b97038a238c47681c711c908fe0f18504841f05845e341e78c9e2574327891512bd076e325901e83331cac8ba414f873e23da084d00909164062081c64b1ac902361b38103041e02340ed80610f7e520c2fc84da82070914107808d03b6103c20684fd094a1b8408183670f76433c0a78b9703ce1a5c1958109139227344e2895b12f90426107808d03b6) (ReplayFast.packedGroup 6 0x748ac42eb803a4b8a174c01d22550b9e00e86f885c700749d942dd803a4cc216dc01d20d90b6600e92ce85af007483c421d803a087214bc01d089100ae00e802a8523056c76f428b854a45ba137d2b5107109a600e964284c74f8c20a425d829e171212bc61b07d9094626590ee849f3fc414b4245852e0f7c127423f803a10ac21384250b2220043488a9a8453185451242278eca2d5a111c4c32739084e9cd847f03024dc48d34211a24e060494c91a6841b059490141ed8d0e13520f3c01d019e339a0f2c65d24dd076e0b3948883b30b6c16e87c083ab111c41241c7a45e486a0e1c19708a6056c97a41bd837a071c0e181bf140507160c0939b099205220dad6010c49052600e80cf008205249a081b7242a48d2002c057089e48c400292f683332a64a2881b683271b0c593414f803a094412b802a827700748e193650ee104b6a019061164904ae20284b7242104360cb853d249d040e0a98102821300742a584492336450c9a24103a4f6596207dd16b00a1036606c81532215036688b8ede811b098c3f840858fb64ec2030c7c51f8100a623b91e4804f3f7c011c2651f190076095801d0d42018404280230c42169c221840b081a00a4242808d004e115c5b2408d803a1a840308085004618842d3802907c20364369808d088a110c20586ab0d5e1c644ef89e512d60b7c19d917522261c2432f89dd072e192c7fc40d9803a1a840308085004618842d3808d025a110c205840d0f521e8c014848516ca009c35586af12d500a600e802913c61ac44df4029803a1ab406c4027803a278c3598972804702340968085004e1ea4011840b1f7e00743508028804f018422b802681b31aac4dc4027804604ac00e86a1010a0184046812d088a102c3dd832d068240641bd86ea804704ac01384450c7e102c04690090a16007420684910916008c4e6402780c200743508085134e169c5af8085011a04b43d8810280471aac4e2401d80c2115c0ea812b010a0184046812d088a102c01185f30dc218fc0138029003a042406c9019027604ac07d84a10932053c0748ba503310366222808500c2008c09585f30c7e0234221840b01b2122c80480fb094214dc29f814f200608fc7af40d9811a04b404280230dc21b4c03085f3004e00a400e91750dde17b42e5812b0eee27244e689c3138a271c29b86270ac21c7c2c1882d119900760ea808d0816007416f8d4d2a2a355c67d848b036900a601380850da6023409683fb002a45d2013c0850da60234096840d0922064c54f402383aa0214030808d025a103c205840d087a03140118491153e12543b287ab061617040e286eb1eca1ae416b402380c2102c221843d01760314042946b021a0754369808d003a1034011802711d200a435d84850dd603bc0b883050612060c883917515de14b406c901b1ed214fc28b41d5810a0184205808b0bf210f2014c0150c9204ac0428061011a04b4222840f081600a42068109021a10f447480bb0d761bac184830706820b4c1fb87ba821304ac04286d300c202340968445081600a400e85f30dc218fc11c917507f604247d08f9b1f3e122c09dc9c9139a189c4e24109811a04b404286d30dc245d41fd801d00c217cc222812b0c7e110c205840d004e084c0da8109090a04ec077818128962f020dac967138a08444994109888a04ac31f808d0816066459d81088333274424c89b8827704ac221840b081a12140718504825704ec042410d80c2102c044843c8207021435b85ff0da60184046812d0b4e1ca4176863d0516172207dc9d513b2189c4e840d9811a04b422296ba810b0bf417d80fb011a04b406c87b30e76021436b810c810b023409680d90f4e02144f680fb0e7a1cec3d98103021b0b8c3984103811a110c20586d922862dfc6ac81dd0689036607d8061088a0434321863f025606640ea80d9036a2e3a06cc10d088a03ec046812d0c7e04ac0cc83d70daa1884030840f003a008c01385f10b822bbc3af831122ea03640ec810283ab043422280fb011a04b431f812b03320f5c3d686d500c2110c207840b1ab607542f885c10ebe45d406c8501201e0f240ecc1e905ee07941c741d581f6043409583d7010a103c20689eb12da07541b2838506e62ce4484898303d2433c06c838e83ab02144f4808d025a1ddc07d812b12da1c9445c8815065227ac35182ea833303ec310808500c202340968777081e10342e585930bd2433c4f489eb12da260c379837322b504ae19a84450c860e845cf410d80c20234111812c81f7021403080fb03aa04342fb85f113ce253c4ee862904d104360ea80fb010a0184046840b0052007408685e90256279c4a782690c5627ac288823303b22d540ed83d316820de4685819883b703ec086808503aa01842f4894f13ce09a4315822713d504360ea80fb011a1114207840b0bfa076c1f09009021a2d5462b80f9059a3b02086c445081e00a408641db81f607549c48029088a097407d801d005208dc109808d08163e1a0eac0fb06020dfc1b181da81f70184207840b08ae07b421d808901f642bc47540fb83da018404480c10876022c22b808d081e102c00e851f03aa35746ad81e705fe29ac07d8bc103324f2c12241ed85b2018410685f10dae115c046812d081600a400e85e91f8600540f382ff047206647c387b70f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3002403c5fb265e13a2400d19525411f3603f82ec8ea31d4485e85a523751b9e3ab853d0dcd1f062d194868dcf1ddc625953121ce1b9c3b147b589e20b5a3b6d2490eda1c0414b47b187fa0f245f047ad8462057c86e4169855a18540b492b88107020c8a347998e2a1e623c5d26d28e242fa28fcaf3210e147a0b4c1692b951e0e5a3887927d51ace35982968bdf2f9c2f787830f3a1e2c63047838bde2f9c5f6878317d11ea60b495e48f4f185415486428f1b431c3b9c989230d1b9e3b9876d060e1a0c3734511899a1442114c2a90451137617584dc825b172c0964109898604223c2c44d1139036604a80d88373054c68141b3837206ca309c6131eb91d76170878c8d4b111c3c2439b8daa1d72127c447049d0cf619e86a483270e6c0c9436d8b0e0db206ac4cb01a90d4e02383528f3f558ca18456b8aca2d620d9c1830365123e18a856a8413024410443c58a960f12101d16f0405035606a848e8f3757bc566479982ca3b423cac6850d261d3206fc30d063a0a0200cc0df00311e4e54484688c5338dc3148fc88f1b1c1c233869e8f0f1e1c75e8f6303163c3a3c3c2251d12063473f476b8f261daa371c7870dc62be43ce8ac48dc71e7c371478795ce2b943cd8ac28f0b1c1c87e477f94022b04563476b8f321e7c5f7476395661d8c626879b17c91d8e3ca87930f1a2f8a3b0c03721e915862b0927f0f710f8e0fe82a904750f7e1f183df0cc50f9e7dc876107ce39a23b0c16502b23c9a3aec6c121a11ab617390e48aab1d942aa87bc8d172b4455f879b15a517be5f390b9188e1e145f043e782ba384a1b7c6ad06de177c575436f95f2176c576421193f6296c2548a6481cf0844073868b176e0dbc5e140e5aa2e03943bf85ef0f1a2fc2108c3e5176a039a0fdc0cf008e07ec07b408181020842131c47104c506960d2876b0a610e2e9209146864b1c5419283e7031258541c54231831e057c118475ba166368a3acd44127251d160ad84bb227d1cc60ae88c28e5b013c10742958fc242148b087db10ae05840c78453052a538a395c03b06511c9601a95f7042e11ac8ec4721a62e53aa14ad31705291c7e35c86ea86970aec1a547038df23a4237ecf8b0df30a7431246f382ca2d14843922c88e7520434b877116ad11b6239846d10a51bbe39e8aae848f091c13e45418976056c71642318a8208c2371c799158d08960c782248db7015c36d46e182b6478a1e8c117092d0b4616883d08db755ec94246d1806a4bda367c26526d91b3630785a305521902365c5b304eb112c13a46c982c25b022d6d4811f8e135434385ac8d8f09f409646c38ed21d7c2af46bd81a2033c26a46bb811228e235ac6f70f4a1d32348c75501f10ad615a86908d670b9c0f6c1ed0e991ac6623845718211abe99d8296838309947c841bf838206fc5a6432383fe011c1e8956504720c8c06e80df08ed1ab653d8a770bb229f2355c7650aa214ba353c14f0cc11a861828311050256f234bc31520c2417a348c5a320dd19f65e786548cf3183c1598af48ce740fc8598f2e8cab0a8c312464f82b6368a325d0af2b2118cea9d86248c5b0a6ca5b462b85ea05e4a0c462982ca1892287c1ff0a1d189e1ae88dd24a1184e0b0815f20011846a7c862486ab07f40154329819e00aa177c111147104662409318820f11fc19a8aba819b0bd402381fd0c360a948e682ef284e49941aa82cb0652017c0668107022e04622ffc4bb1c0517ee25d954c8bf30aa494140ff87b2461c07f401980322e2a232c61308c917d6239846d10dd17c60a78aee8bd7118c24845d79a9223722ddc6150b75172682f813b0cbd16ee15693fa8b4f0a6c04d436b8536186c16685a706d516be2b884fa8b4f15b4330427184e24d62195c32b036d103e20792828b3711c47534583a7f20624298456f877e3baa2b0c7290f7114ee921928c8a5342cc775451f82ca577228bc60f22f51446265920f24bd13e627c963a8a1f185c2b7450d8986450cb32450780662e2227ed191052d1376176861b049d0d2e1a590be89b7186c10a422983fa08a2255d1631b6d129639d8f771551121625a8296874f0e9c77e44438aee110a23bd55126cd11d62d994a288cb133414b445ba1663bfa224c2b3289d111630d911c888711c420a4413899e585a207c37105ad1036a698e028817132416b43fb89920bb21fcc7652a4e45521fbc4c322860b8c30c818115be4e7a1f7c60f24f90fae30d82e287c311e42409198875f0ebc77543c980a20f9c31243c3853e1c740b18f52877f12d49e643b9887e18ca1d7d3991f190e9e06791491fc10e7e23d835d241d0e5e9a78fd482930524a6a438f8c360da616e8368870b0bb416e908087071c740228d67084e11ac2b891f12c010e0625b93692b890dfe46a862486fb1c748a8437b8d9e1b442164379a82a450a1bac615055a0d649258a9c86e7185483a436d8b7a18421b5c2cd05250da6a099071052d0d9e0b18ffe86c7024c9bb4345a4f2211a1a1c0e904710cee17384d4803b00748c24337803a4a5a19ac01d118d0cc600e8af0865b0074a5c432b803a48d2194c01d07dd0c9e00e8808822f007408b4247803a091a083c01d020d0c8e00e8e32844300741104301803a41da17fc01d25dd0bf600e964e80f3007403c4143803a050a17dc01d255d0bde00e932085db) (ReplayFast.packedGroup 6 0x9ce29f8d02837f06fc7558e9104e63a8c9cd829b0e320abc7564273a2ce09cc7c78da100623b1c9148ecf0986152c96f4273a2ce3a446cd960f1d4906fe42a80c1037e3e3c6e48fc1009e22e49fa8fdf0fa20bdc41d90831fcd06fe42a88670cae100413f888b0af606fca9487191b96099413941bf8af600e413f8455037654a438c8dcb0ff209940c0938d16a2285c53b8457172645b40df488b9b823f0c13286690af22df232bcf911b6e195c7c348558182011444188551f1e37247e6811d00624d8c51f92bf1fbd215642a818108fe00a48f28dc311e63f2a014d607269e31cc0148dc690ab060423f91e5105f3e249a78f8c90232ee4a1e47198cd200e456c470f83164e3201ec03d1c71196696c80c68bcb133c16b408d9706398201ec9190376023401e80c6882b06ec06342c98a92532201ecdff0bca00f46ff42c1831e196201ec03d058238da01ec03d22ce105471b82c90e1e38f220ace3d1c6e1054387c6691c7d0b2671e8e351c7e38ecb4a8577059220bc15d829b04b652b220ace35287a38fc2bb88470c12223c41d862f082a1c2cadd408d923206ec04680c6884710d42ca84228cb3062c7064657ab9a4232038c03100e1023648c8dff011a179621d96d1089b38ec9a78e36811b37fc71b91671c6a0b0471e8e3f1926323c0468e2685834d3c17b8e3a811b15ec01c85b5089a182433485e505821964929888b0cae20441e6824100b20232260c29f0b02182420184550122015c7f2908318a2210441c87190e1e22543f38845103a2d2491e84890b724bcc42a80af031613022f0c66d0bc1246623c8f49018638e423cc91908f2385c4928e84890312048f249259252152c0609495124924a60e289279dbe3d1c36d8f4a924b060426191e508d63d1c6d78f45116a00cc513451b8a3654fc76f4479818611e2491c45501221824201908318a220e43858aa3103911e66ff80c51b1a042471d8e37081b528436d884f081a1fbc93b4109a9b611e40bd8015021121ce4398e36923324647a48919018638e248cc923124a385c9cd81812ce224647a349258182385a491c0c31c7a156406280151bfe325471b8d8d287a581c4278e270fde232c82e8e35057650cc8638e3e920b15dc48249218cda47d2482c4030c122414846491f82f624768f284790211246e2018609210624164208839112a2074ac984b52b312266335890480e31b7403847d789be10dca689491154d0b062f28659089a19a42da86090cae0f34929805700b60b022f2c577113101c6132857900e21f5c2f249199e9a3d3c6d785e3054e3cca48bd5d51fb5245677e816d074d244ea8186548e2b189438a80508a0b1324282412782de049a46cc1c51df1110e2218e3c895f11c425741fb82de07ea282c1750a0911b623688d8820f060c08344dd83fa0a9c26e4911831655ba487c2c51fc5225e91393cc90df1b14198464b82b61d6a158c52f0a62132c266889684e70aac5994235856209cc0bf82f503fe192c11a471b8e3621ba486c48303ce0814676490b899e0a5a1ffc3ff03ed242600f804d25fe4522483c1531b450f8e1548d6b218e4a7c1f1820107b25b1a482c713053e546a240c47909020cc2481c6250caa057c7a749019972348c5a38cd491c339ec66993da85e723848d64143808e431c1f182f3028523fe456815b1dfd0946232837304a20b5a47ec9a3179e241ca7b48fb87fa17ba47cc18b0fda4cb247bc15525f911f6a50848b08f917762ee8c3e91e700c497d48f188fe55a2477c225293123b62fd837e91cf57443124897a1f22cb241bc15b1df91fe608e8f4e82bb058c0ae8ede8b074f34312436183120d8211bc04b218e168c15481fd106e08da220c4050976023c30484410ff20ce444b88470b6a4dfc96486570016121c3aa85828feb47b43fa951127251f0602491a32c5a1f0407b47058e0a239a458c0f12c5a5b0c45848eb840a0a4a474c2a311c502fe91284b5017e594498348538546214a473c707052d153e156861528c907ee17a81fa824f0bd409395c1268249942a7832091cb1c742c0935b2aae210421f940886c30d84abf48e3a26210fc42947a988fe28a238ac7130e2a3f6226cc4d926b507869668b2b01e105f64d1817d0d021d220bec1fd054a28b44d187490d0e1a144fe414b896a0bb2076c2a502fa13240a583590f524474076861d03c24d12470c3f30c49201e20184712b390d8e38e840509760d8c40e884710c6201a46dc5771729235e30d8b2122bd234e2da848b186d1e363c6929e83ab1cecab981d517292186430963c919b4964a1e48c7a6ea026a460d4d31df9221e0b88886917f1e8c8ae48bba2d2189245cc03325f522de31291691de5229e0c49566914719a4a07489d82a649cc781432b8656534a2e4c61b0b9105de2648177113a534a450c73f156922769a0838929f10cae264804702e24d041954887a1624d04a8681b6910b112caff488386260c4403382e888eb11d428a488188e2574a43bc47110e7496c46448618f7e0f5c3db434f80ae024422588c902564acc1a7472d805e1cb20a4c16d19da0522406cccd101a03da429c16510a50b2e165866090a7506c106455b8ab61cfc58648358d0e5ab2418c11d0fb920be9d692d6905b0ce442392d6904b12dc29b871d09c5205625b86c8901b430c07748098a7e)) (q (ReplayFast.packedGroup 6 0x14a47c5483784fe00f471d821b1c7a389c71a8d8d08e214dc2bd936f10821f1c41b855d256e014241bcb712be22d72367cfdf287a3f2a328d0ef0c811236246855308f2018400a80c50a0e19443678471094a42cc41b88172156381414d88391dea335445a82dd0996573a41bc8ad0f8a20da367cd1b1f1637143e28fd90c2a0b7414b877d1f9243bc9d1829b11b119466e08fbd005e42cc77981f31f75141e22a8091007a38d46c68403009e4dbc41c87e7108a42cc70184bb103a38dc91e865120c9123623c8061018a1234283852921661b3c7028da31dca3bea367cdc11f821b3c77948978342368a294cfbd1fae3b946e245079f163e1c252c8ad02b614a2246ce3d1c4e38d42838d8c85df193417780f088f311e4030848d094a0054062892d125e24c4407940d0a6e12dc01a80911266070c49a8d131f9e3bd44298049112e189249ac537096e0244597813926fa18243128189289a3bf2499cdc31b9654e404249319b8a3f24a50884723da0124354949f1fb124be7ea8dc71f96348c01a81390c4a07cc0248ef9112f225c31d492d886a3e2c7c68db719ee12dc29b804f005e070c77580490c761094a4f839f1f22249642986248f871824150866b15a911e6030848d094a11e4062871b88aa503438d87c3096e14dc4928035125a370c7e6826503862c8c9868ef50312054460b8628925b14dc22a848b125650f4a508dc8925712dc423884b23da21d4b4d85150c4a1d543ab80510aba1cf4ab5492588aa3e3c6db8f89053b06cc14e943d0ca62ea23e1cdc71f963e34b038fde8e37503438d84b70f8624947e786751f99249622a8091119204ac42786090fb23f9c3238dca8f873e3c7c894171f111c6e6e38f8d0f863f7a23ccf8b018a11e2252c4a5101e00f471d80c51b1a024471f8609165e38da2dcc55d235d12362a991af0919146e9bd857129151236062848d094a146c2dc892508aa1c6c7e6803504ca2d4c591815102ca056c0c48625182e3bd2492c035018a3724b0b84cf1b465934491c7db0f932114a1e8dc28b7303146db802f21663bac0f98f888a37146c2dc850b0e363f343e1c03508aa099433a8b53164605440ad8189074d1c6e01a9607027207cc31281a11df516e60628dc90cea372a28dc55308aa3e3c7c890b30cd23bac2208f88894b389c2528e3d2c0e38da252c0c51b1912360308f8b08f3371423c8fc889133f5c33a8fd888f3581c7eb4431a25e50aa1a5c59f0906468a15fc4b7282d0af601781f2853b1154a1e848b2c21082eae88ede83e7101422a80910976056cb2687fb0fb61f9c40e8651146d04e601a80912d361f6c02b840503b21f8484287df0fa621143f3829d02ca115451b928d086201bc904806d057a0afc1bd8489091a12842dc8261183a13ac3e484b90e3504ce02784550d521f6c3f380a90fbe1f4c42282a10c1200d40488405240256e4a9c937b0266082c3e140af8fce4164057834b027106ce22a8091080a4d5ca1e40ab90424d6a04fc6e100d90186030809f2d02018404f84d708f202ac79981b31b5e10ecb688f4b1e8e2324423884b23da20ec43a84fb0ae2185463a927d0c4a0144afe851a83671f147a740aba92a3d1204fd4950b96135c23c817b0ab2248c04f80ab03e60054252805103660bdc63a8fcb0df214f43c18083120354fc77a41b388aa49548cb904b0312534c48088d9053606cc37c48d9a202451c3ee849d2b5d07ce0278fbb05ee31d47df86f903e62312055c5591f0e04d467a8f890156465caba84c910a9027e26b8479124605eca4a85cb08aa027c49288d91f9e230692a919720963f840c486db1181249626b847908aa00547e186a90fb61f9c825818929a62474b47409f9f0e100c02780151f2233d4678860901fa451c04f8cd91dd64edc48e8f8c924703144918db7292a03146e08dc3232e371c63a88c90df24b044234923818a05eca4a8db71b82372c46cc2a1124501860308f4d11b23ccc7a2925711e720e4422943d1e8d23668b38daf11173d3479987f9ac0e3d1a030c4d708f211540bd85590ff2222c03088d911e63f0417b891b9fbe3f3445488b3119123ce01782651dca2c8c0c482f729a65a3a46ccf8f1f0e0bdc7c48855287a22ce2649575108d018645988d900c23f9a46ccee50cea3f0a459c45501223e3c7c389051f21222e3fc88b3111603146e48dc10af613ec42187e50c2a0a5c2648da32bfa2a8431248b38ff205ec44580c508aa02446e48dc11b9615ec48d488b818a36da3fcc55902f6012489391a722ce5ad48bb90b7277e1fe442a88a92c0e222c689929891533f7c7e686db1df5222eb0386751f9d21567c48eeb0db63e323fcd16722ee5ad438c4775805e4e32326c8a9295603ca219c64d08651c666e18dc70db6368a387cf4725aa3d2a155d49125a9084e151809c82eb246401e81bf03765254109817509920714989854b228622ca109c0c108aa06ec02081812c62084c15580310e1e12060c081bb19aa3bcc45c848111b11c3e08e870e8983533c02842ab81820aac109448189861202155d39b1b8231c463682ab055e18946e584c11b85084e6db811d1f0e3bac01982128857062c77c41bfa31206fa109c18b2691061606081bb0c9210ac0c281810426449c23f8b930b62115c8f2833516721dd493885ef00a1195e6d188111b85) (q (ReplayFast.packedGroup 6 0x4cc06286551b82451c6848d0501f907660dd80a5026638d2069c1bb014a05a409980c500ee034c0ec8e351b82013c0178fbf038607cea2d8ef283b338d40ec84b70a6e24920ecc609202e58a47d940d383760294099807703e63ef42ac80d303b25a84028820d8c921b9a0ecc1bb014a22840b440d3837602940998fbd0ab207cc0ec80d3262a53bc88d93a081a707cc05281bb123204cc06281d91f7a06ec0528133019e059c0b48047087a157432a807709924814a7780d3264a1cdc0fe832900ce0c24375837702361f746e041f3814a06ec09980771f7d07660ec84bd1de507667e094171f7504e622a80910c121c744034077818601da097c5970bf101de09781bb014a01dc32490b3041904be05281bb027207cc15e85cb025e11c401b840300ee081c0628455012242ac41c88430fce1f943ec82f9009e22b451b81d92c9a059415d88e129fa189217cc40308aa02446e58609103a12ec3ad42bd814a06ec09c80c503e604bc238803700ee42ac41c88430fb20af402788ad220201b489e815102ca0a6c08d825b0c650af620184550122372c6e486090586207432a84bb112d04be05281bb0272154c09980c5002a01dc09785cb040e0af448f8d151fb2346407e91470bae19f4a8185f708b10af6062801505f107ce0dd80a5027204cc06282bd1b823eec01782f71f7a07cc29042bd818a06ec0528077026604e400a82bd0d0e172c1038d091a0a370407e802f2c9a1482343c5cb002a081c6848d051a1637047e18fbd0b1703f42eb856991fa162c5e7417d8ad205f2341c1bb0f611a0602587508c9b1014442437580920dd214fc035226505ae14f88e481db05ac076452988964c9a28dd0910c99141e22396aa873f1a241cf432582c60c921bad63706e904ae225812a86471a34191423f809608fa097c2bd040e11542a9812f1b923f5c6948d250986563a097c64905f242cc10690b3123e013c201845501223bdc7ec8609211a04bc97342f9923e371215ec455057a37047e0802f21663bcc0ad964d261a1f6c12d87e7146e0aeca8190c70c4a228c7e1420d83fa083215ec91f1f79083686382a905ba1dcca1496ca827304cc0628506826701843248133294e0af41068138857f156446586d90a5104e602594a703fa0f4404880150a52031415f81391fae3f347f382f91fbd04e601781391f9e3f2428d88a30bff516c3124139805e50f4834884704b647b4a8185d71fc23f6425b85370271175e32a9146857f372c6e18dc71b8a0afc6e445298ab2459c23f88cb0da631cc6918d1310f600bc44442bda94e192406282370579110677e964d1fb10af68599177018a154c0258883294e11047eb8dc91f9a0af477d4441a94e146c22084588a37370c7e78fc91dea00bc334940f02b61894a99930c88830b7402584550c9250f442787d90fde11040178a3720d228fc9ac82bb04b6046c0c495032a9e1e7c26c841d237a034426580f50a5e08b4115916e89b3175c59444419b9637146d18669088112361738748873f1a04343868309062cb219cd4ab211e2ca214eca39022203d2112c4b70a6e214a099c0610c92529c099820d989e08da099c03d1c6e38fca538133216638fc71e85ff282d04ce304805708aa02440958e3a80c301840b4807708f20a74099880f00c205a403b813308f23d2410682251b5e3d2c7a780910c122cbc7a34225a9a2137c7a58f4f08d61bcc0488609002a18946728f47073e529406c88632459083679d820d101e3d02106cf3d0c1214dc25b8cdb19ba11540488f39067254e4597887110c636b4993820d29a2137c112839f1e6902ae201845501221824055413380ee05a4030847902660a7614e8f49006a3d14155cf4b10ee3d1a14ecf3b1e7a3cdc01b88771e7104ce099829d091a3d1a14ec64929a250bc7a684df292210dc387420ba87a4b4c423848b23da5a6c7d941339e763e3c79e84b70a6e04cc6d68f390273115414e41339e7a3e3c324843729a2137c79c942f055501de0b4806100ee04cc23c80c702723d2421d84590a6a14a47a2413988aa3ccc7a28f4909b23d3a099c07702d21964030816900ee11e438d8f331b7e146c41b81331ee200d409c8fb703e6082a099c03522663dcc01a91330d521f6c0488133027254e476f83bf1f7120de01a8db3226636d228dcdb11ef23df430482a10cd6146a38dcdbf29a2137c96c8f331e9200d400a8ce51e9e014430482a10cd61c44894940f01b215ee1cf862480ef05a423c80771e663d3401a8f450af623cc20c452988e2180c2f28ede89b311c426c407782d201dc063448d9b5e581c7a6407789be53443628ce51e9a00547a3966d0efa0a5c03b84b5282e3d3a23cce1702d3018423c848d0a52172c22a80150e3620dc06281691081136620180350c120a842c084d882d321a401a940d11b221dc68988ad03861f143148ef502d23f3a46cc471006a348c6e38fcb115a44040f987c502a20a6c37c8ef92b963f82434cdc11f7e3eec0278035038614dc22a848b294224ac49a48419f0e36dc67a8cf1297a4dba41bcfbd1f163f540628dc51f921f147ec88d9276a1b6c37c82bb0b763bda38dc091007a38ec7138c951c6a12dc29b8039080611c40628d8d26de20e49ee8869263e1c2c30386091c7e0a5c321863f055a161c2c98ced275114a606288370e36) (ReplayFast.packedGroup 6 0x83c6e58d2f29a2137c2c8846b08f61a7cae982dd1fc1083ea538609041e53446e4866928b644c4312420f8ae23bc42ff41d98a8a03840ec832b041e0af2195c437086a372c6db86751b9107660ec832b057b3f0c15e8ef286570124213842508d611ecae9832b05ba0d8c1d3cefd000a3f3a1b1c0150c12526c66a8eeb241e19d477d432b9fc23be415ec609293507662a281d9041f3f0c10780571f75083e7c393b10fb621143f3829f00a200d40b08455041e4bd47df8189099e1544ae08fbb20ca14b43128487086623a20ecc161002a012421384250ae21b14235847b2ba607642678331279a34bc104cef10c4907662b880151f1a3f8469186751de215ec7ef40e1841207640708077014a17e404a891926de20e442187e70fb2339400a804f08aa419415d8a21218e23bc7998f4b20f609447a6420981c2013c9fa87d1107647b40198455023a4e340c581891172599c0ec80a5057a00f45108208857b1f749e784fb053605440af85710c4a19147ea914b1ded07660ec80e1080601dc22a8091014a3d3c30485f9012a0af448c423383fa4c540b895b306550766070804f27ea1f4441d91ed0066115408e938d031606243ec88b92cce01dc0ec820929a64e647ea4209814a0384b33803308aa04749c6818b002a10442408ef683b300cc20180a5007a4f3c8a381510536240c1d39523210615bc10440e180ee03847a285f901c201dc00a8ce503b208cc69f8f3284670114a4f87f91e99076603b80e11e9e076479986090bf202942908919009e1154048910910b2189476f815d06c63d1a0ecc07701c217e402281d9014a148448c860919ca005402788d50c4a090c38e86351122224c3e9908520f63d3421a863b084a162423588dd104a0b747a541d98ae215e431d8f4c830b029406340e183b2038429080a5030a3ef40bad18902e906160c281d981c2148471a418581c2076408e84550a8a065c779817303090766070811d0a4211542c58fbd0a8a065c7799169030b18940b192fd03b259d47df40e181c20614b5480690c92029411b80e1030a5aa4290858b075e047422a964b1a7a18940b192fd002a288430a837319aa597477c418581c214840348649014a06140168031293e08dc7134185823a115429080a5007a592c70180e12616104c71d40e18bf208cc07094a7030a3f5c8b1816d1dee20447e440e1823a1154b25854500d201dc42c862502c64bf40ec8189122a529c8b1816d1df619a40b496c3215a03848ab42338bf214842c5855b04660ebe7eb8f8b2c0e3f22119c11d08aa592c1bf8545023a11540b192fd03b206241d782331229156e022863b0b1210d421286c5002a047423d855b1f16346c018869f261619f616e8fd48ab7011421a842508f618ec2c486c5002a047403b8455014a592c2ad8d2f1dfa052416e869e8ab7047422a964b008a10d4212847b0c76162436280150ab63bac67b882f19da0cc22fcc0690bef029403b80c68b1f065c77d458b814a135c0ba455b84660dfa290c06900ee13860528479812a031a1ecc11d0a8a46921dec18312390ed68eb92e48757026c1c4d055291d0e060af82a30e2644a21bbc15f21be084a17cc38903c10af69b788390fce207425a84bb1dbe4d0c9cb42338e3a058c2a2803125d21f4443283c3077a13aa117d1bd23cd07ce18f830d025107663f6904a832f055c47c41699466115c52140afa0b206740574133880a02441c040d382ae062cafd946680ef034c0dd80a5012a05a403b864901d903f6738922c81a701dc052864901a603b60238615055235ac86381fd0f1a0f643b9858f0b420b4ca818233063a0c2412982210eba0a5a069c1bb014a030c23c4077818603f403b80d3037602940b480ed02663f8429b8471114a180c0b28efd28b63eda099c0ed1c7d03f606280ed037602940b480d300ee115448c8fe101073f646e5855902f6020c77e84c92aea56047e74083809e00dc0cb808325ea1dd4591829b02b2046c12d953b1f6d03b60dd80a502d2034c20180770122182406280ed01fa00dc099931f10ee20e49b78dc2826711c43048455220259bc32a945b1df103f606981bb014a05a406280ed0c12100c03b80911c764c7c41c936f1b1903b606980ed0266172c05281bb12321824103840303e6013c9db81d91a32345477b80fd28b6175a0ecc0d3002a182422a855902f607641178d130ad108be20186550bae44043ed846b271e13820f9c0d301da04cc05281bb1232182422a8dc50ab205ec6e181d98806024446488471076207c90c90aa826701dc05281bb1232172c10380151b8e3f546908d1d1a46162a076c13301a602940dd89190c12100c32481d9009e4edc07683ab1fae3bdc853945b0ca903b61038455012205ec4828d291a56349407e8efb01da175a0ecc13301a602940dd89190c12100c6e28dc918e615dc16184fb0caa20e467f80ed1b4504ce069807708aa02446e38fd51fbe05ec48240d3818606ec05281331f8606ec05281690266031403b81d901a63704027802f1f7e12dc29b81c310a607cc31240d381a606ec05281690266031403b82bd05f23efc7de822f037602940b481331a160144076853d0f063bca117c55d07e645fc1da87910ab608bca6784470bda17cca95883c85f331dc6ea8c790ad10af60ec80d30b9606ec0528169040e)))) (q (q (ReplayFast.packedGroup 6 0x4f3c3ed90590fce1154042861505ee3bdc14b818b270212d40ce408580220034312815f007601dc09980850df20534028855703a905360af93cf0fc245843d6842b236d04ce77b96d91fa9034e052800d0c9203b4052800f007a17dc00680110076005403b80a50c2a066448586fd1faa2eac7e44043831612eca3380af10c5003e0068649014a03b400884710a8a003422a800f00860dd47018157031612eca338863055a02ba021c01108e215140068043068e380a007c011001e034c71380392ba2004471d88771c6d034e00893ef02c21f8484283bf2371003e006801108e2151422a862502c6010c00780d30bca38ea069c18f297e4ccc056400f801a151400884550c2a242c71d818f096e003ca5f8653268d010e312816327de106c3f08571210a13ac3858802801b038400680430182372a021c00d012a02940ba800d002203840b8800d0182003402180410c12038422a8dc50a8a034c6d180ab82da033c26780a3029a0a3414b4043812a0294099817502a2004407080c11b8e371425b847102c602ac31280431b6d04ce04a80a5026605d626b817482670044070813302e311c41054133812211540088609080603840608dc7266e3712006c0a5001a135c01e80110356152c261958d001a06ac2618297026617dc01d80a509ae00f4008803702e23bf497b8fce835704cc7f0934f1f9d04ce0068015026606ac0a8891c8357003409985f7014a135c01e801125ce4f3c3f187db112a06ac23585250c4a589c02883532b163f320d5c8a5002105c622a931502e2033c1478909005504ce052800d09ae00f400886090bee00ec201807708aa0244099815102a6057c31281ab010a160415093b1275e1f8c3ed846b112a207431a84b529d906ae03b80a502ee3be49a78ef48267029400684d7007a004430485f70076100c03b845501224b9c9e787e30fb62254422881d096a1f1404281ab08d6221c09996d911923bd2099c0151a463f7c2b486250266589c02841ab8022003405284d7114a00f2099c1332db20d4c77d413386a63f7a042c015014a3e34b6c81991dd500362fb801108221154052800d007a38fc2a284710c12034c701800f1c76133c0998e27010a058c2c1413388aa029401e860901a6380c26781fb0c4a1c74b00886b10c622543048c95002a06ac0fe872b1c6e017c5d6954b239502160b58582801f029401e8455026500362fb803b00ee0dd47ec800d1faa003c0af88e701b1003e01d800d1faa004497393cf1fae1f8c21d8895001e09e4a8186252c4e3924028400f8f8a3e2a006c0110c12115429f96d91dee00340af8625279a516c25a8f8b001e0212006d6d91dee033c0c78037279e4bd43f187db0fc200340268805001e458419484b5039e07f49e6811b1f1619542c0872486eb57540084363887611621a9c43b299d0c666e3934f1b85076623286150f3e1df4b2e952e8203063ca8240d18092516c1529503179e268c35088f501be16448de912111ba03441a94029819e05bc1ac9373153a0c7c18c8c5480230384014801102020304020949f01c237240708a210cad0046014801101c20764105c0c11b89076604a80a502e9004601480e1002204060608dc08023030400894a701c237248848656802303042a280e108aa372c6db86090202368c0ab818b0022218c47641018c1203846398545008201dc052816d0c020a6c0808dc90cd215e431887c9111904060208015086a18ec6b383830af500a632480a503b203b407081d90416029401e80291b8200ec7de807702023f041ba83631de50dd600a80a5033104067c3803500760054052843b2da23efc0cc8c751de6306444e810080530384024949f06ea3714940802886eb00548b38d1b03363f54107d34f1f9100a600a80e11b8a36dc6e48dc30cae05c4014420b83b20054070820b192a38d46c6819b0899082e0ec8649014a03b422a820b1f0e00d49c987db0c2a1f9c82c88bd1de6083c4858fbe841f1f848b087db10ae05842a2818f0e42574a105c049293e083ca6884df086e11acae9820b06bf005415e819b19aa001468942bd89be11acae98ef9000a3f2a105c58d0092527c324942f08263e346918fdf1f9652441ba820a841f03846db8dc9006a248c9c941d981c201dc05281d9007a083c15e8d0b1f863ef41198ef306be3f041b1c8111f750d7e68580150ad21954195c1031f750af607082bd1b96459c7ec42bda94e005403b82bd0656459ca6884df1a363f5c06c85710b220eac46e89a30ca90caea5380e10cae372215ed4a7008e0054070845503fa516c19486550c4a01340af809b0fb61f9c42292f901521b3c0c482dd099e534c8a2919b1b8a237426f420f802a02941078dc11f863e1c7de803b0cea4ec47e087e30fb610ec44a81991de6054c4618fbf123a533c0c180512c4e18920ccccd929a64c54067817106be24740cc420f802a01241958425084e449c23d8fd91a363e2c24493b1241e1f6c16e87e71faa4be402b8fc883b3151400a80e108aa076471f8c951c6a363430494d109be11ac23d80d31c06083c267886e841f115471d8133826638da0ecc0e103b2083c15e83a7073e529c00a86092936368c66a8efb29a2137c334859108f644c44b4420f8a8a07641078fc328b619543128fbb28aa2ebc474420f82c2151400a80e1073e) (ReplayFast.packedGroup 6 0x18940b1854525fa1fcc8848ef8819b075402785450292033441740718cde01c20a4cfdf1f1e4d8c7e64029802a029421a84591ace50342af846b0052235431281632c024cd44318fcb2d6e3be2014c4351ace011431d85890b3200a40a48b7f067d02ae0228545001a08746e6811d0fe602ac77f421d843a08ce42c84dc843b151410e811d002a01140cc8dc91b6e15e4a068dc305d6113c6d193810fd20f0c1bf421d8a8a08cc0278015008a06642a2821d0fe60914066c0cd06fd09161758eea84670bac6e18da30316055c0da421d9f9a0bac227858e83c30b9c34041d59b8e1dbc6e141cf80c2003471a8e41030a073c71d876f1c6d073e00a8c9529a2137c362847b23220a5c21b82dd1c92144412580512d4a1d2460a8e3c838f186430b88dd237506e66239475189106d63f693588357123462f407b809210d403d4199886a18ec21286c5033106761a88d8f091650b20bbc545001a39bc6ca818f096e4df472e413389b609da066c57920f60f0c3e8406180c203347ec81331f863f3c9a791971fc104ce03080cd1fb2459c27040cd80c20334aea8fc2819b01840068fed019a137c23595d31fc23f3c00282eb1df903360308d011b9501ee31d96bd0849018603d803709c204cc03081532db24bdc9738fcd08765b447e5406180f613840998015001a05dc0ce8061035622ac32a83fb19aa03320d5cfcd269e465c7ef4061802a34dc77f8fe909920184455419d82661f1441791971f1105de03d84e10266029421d819d04f2533c02896d12b7e05dc9a782331df105de0528ef51f961eb40bb8624833b138421d807b02665b443e2882e826700dc099815317664bdc3f0908526563f22099c13303560674aea8fd71dee22ac22286548357005421d819d04f256fc0d5934f26363f5477b84cf00c228bc8f987db036715c4abc41ab833a104477a8fc90a8a4fbc23882950fc23f2c84284cf03f606d20cec19d0f8a4c6c7c5419d9f92040c7c44133801a245a098cef91172368a081c471275d01ee08181310266005403d8d0b06564984066865480f704c403d8ef2826704c403d8ef302663702098c10300f613840ce84df29a200548b381310b2206ac68d8fc911ba4d3c33e41ab88d6005400295d31f96344c16e88dc8263137c23581ab0a8a04c20d5cf8b0da23f22098c153000a12ec0988f88833b335426f846b29a21b1400a916708f63bdc06c91910a8a574c14b8ef9096a133460e91bd05423baa0ccc589071d040e03d800d1f8a040c26f94d1002a00348b3847b033234dc7ed91bd05ba0af20ccc10322ce137c235800d1dfe03647ed8f930a8a12ec0984175a072001481741038086003423f81030546053409c81718a4a18920a6c00d0a7e4d3c78d8de5023a06e209ccf29205e37c401792f6820700344188dab02063792021c00d1dfe37340218fda8267054c01791d7012d010e08e85450085049e08e802f26150406a5482eb096a214c7d940e1801a34046f8407b814a1384070810100f6342c09382331f79049e03d80cf0a8a516c312865510a6515425a84b70fc61f6c3f08fbf10561f9c8b0832500a215443b2852f03124d647dd407b802a534426f843722ce529c1cf847b00f6346c7e482db072d01ee2c88571002a033c2a281611de21894a7c816f0c4e16c436b8d2b14de01ec10e410181c2138401d8015014a049c08081991f7904067c392610076033c2a28161020210047e085791de218940b782f115c6091c22b879a820305842a293b10fc242148b087db10ae1f9c3f1882b1a0a3424067800d0b963eec08093591f7e062426795c10c4a214c4748ef1064a580425c86770aea17d444f41278076005406794d109be459c241847b024e3e2c68d93b105b646443ed8fd5052e1f9c67692f9009a2d2a093c4df090611aca688571086e00ec06780a50a8a058477895d30c4a05bc1788029038e59ac12386eb0aca242c5378fde8053120c2c4802881c3138400680e11f8a0054a6891670ae2164469b8fdb0c4e15140b0820881c313840068fc5001a534426f91670ae211ac7c98fdb054215140b08ef10d920efc31240d38c2e2372057c049033101de217884b10ba12c2030c29b024e1952021c18b0fea1ffc488401184aa0c82007c6a923de191a006c00d014a003c48c809500c219240768077001a0294007891901c2025403080111b5e3d3c7a28f49006e3d1c0218f4d119a2832021cf4f014a339400a82330ad23b7c32a862502b202743f188952a4a0d4c02840119b5e459c7a4400f801a038403b8daf018201dc0068e17014a01840708daf09ae1154324809101da3d3c304800f1dbe036425d80111e8a100c23880370272207431288392afa2f3a008c077001a029432480ed1e9e1824a538f4d03663d1a007c1fd28b61cac32a8625009a3d1cabb8f4529a2529c2b886e91e990036008800d001e0384157939b0415004600884710a8a02bc006800f01c21154157967102a2010c0608da2815f0034510800e810b05bc01ec615055a0d642dd8245182d003e0068011014a17dc007803d010a034c006801100ee11541568c750c2a3bdc06c818b17661f6c14b84b5015d034e01d8411019e05bc178816f019e00541568cd906b24f342dd8c171a362a3c1e381e0810b0294007803d0bee003432480d301da0044006862502be)) (q (ReplayFast.packedGroup 6 0x183c3b285512dce0af434c87bd0dd60c2c883826c832f183c32f863f0f761edc2f483410e3d05de394860f1f8e135423196e70f4a2f340bb4005810a0a340cb941f00090cfe2d682968657183c21184f9235d0c965ab86972771091e3a09413052e220ca038506836f131424884c70c1e28d4070863f09de13cc0bbc6bb08b103865ab87710a0e0c5483040858052288404240af801a3f6c7f1876f1fa102b60068df1269e3792042c0850052104c00680ad048e02bc0bb80e1269e114c6f2872d2051038600680e082ef00340bb8e66815f021401480a5036e4a0405741b786260c3c0db9560863300346ca8e6f296a1fac42494a11cb9091e01480850826091a17ccd7b1afa066a123c247010a00a4056800d189e534426f858d0b3e11ac13c80cf052a113c02b934f1b12361c81c8fab11ba058401a836125e90a5681795d3205109e600683191ccd091e014808525024ca20cec00d048d021601485e5033a02b40068085041e3f140af800d006e3f6c23880fd05f1083e0068e40810b06740568029001a083c04282f1202502160568029001a02940428151007a184a042c029015a00340528085006e40047d9847101f9091e81c934f2051083e00680a5010a392a0cec4c9024f0b5c01440ad815a288401440ad841e00a43078297096a0bfc13c812702c6091c056819d0c1e504c17f8d0118fa377c35792b520de1f6c2d3419d80520bfc3078297096a09e4093820f02c6091c05685452826364464e86af0c7e1c2c72c92b50f9e218c13b84eb005a48aa056c02925fa02b40ce424785fe313ca6884df086e00fc19592d9019e1634235830506220cbc2e28247164a327cae98d7e824f09e410780290c1e0a5c26484b528260bfc14a81271ade39846f486af005e41bc14d83b4852b4b641a8427980520bfc3078297096a083c13c829502c60c949aa8fbe864b00a471d829582c60c94056c18f0a8a574c14a80ad27261ff4000931728590c960b18e35031e15148dc80ad10c509e601482ff0c1e0a5c25a84c9041e3f54014853f031e38e40af80ad0fb64f3c7de40ad88a61f9c42b80ad0a320aec3aa936a841f00a45108029014a083c0638049101e033c627843706560c14188832f26e6091c0b7812d1a95083e107818484672a442af420f8052183c14b84c905fe029401d8233041e1dbc19f8e4711023fca107c0290c1e0a5c26484b505fe083c4078351024e09e41929023005e08549744127824e0c921a8c60f052e1324627843706560c14188832f0d8e35c2107c1850052183c14b84c905fe029401d820f046708cc7d9433f807600a4307829709920bfc0528232841f00a430782970992083a093d351024e3772195c60f28261abca6843259cc24d4472b43199cde1dbc72e41578632055c0b08e10863357d473342f9a63640ba178c00d20361dbc80540e181c240e2055c00d015639ba0e6c11b039a066216dcf3120825b6481042c18316063c79442bd87fa0e4c1ed87650aa214c429784630929093e9a78e4682db0a9c0fe916305da05b412741c986c613c4176417f82fe511a0cec19d1b2100160b081c9000a4012146c1d505824d4c146423382de0d641199488851b393c3b78e4c84f337a49a78ddc848b5b649a78f16846705bc067861b279a0f7c17c421d9e3a4d3c795420b89224654af941fb831629620eace0d269e38220e7ca5f08ae29620e4c0a50f0e231c78541b5823a1fca068cadd01a1048601d81212a1a4b34a7341b381ee58b4a3c419994162c440e48a5e832f0a54a2a4133831e14fc97e81b51bb9034e2a584c3233e5112030d00504e63c2a018c54b06c500a6006802900c200c40608dcd0302034c7e2847f23ca3f449a78fe281a7003445c8033177e3f8c3e883cb23c903362a583f6806300c4066802901a604cca4a8dc11f7e5b3c7dd413380c200a405281c52736060402080d3019a0054a2486250292449c23f91a708ae425419a8503273e14248f5871911521314a0a8b57237a2d0c09941499b823efc47b8ef282672c1442a40d380c2033401480a5038a04c40c58319023a22e4019938d089e3f2a066c0c100c3018401480cd001a0fac72040cd805201840068e411c7614fc0c783fb1c0612f49278e3681574d3c72e4077941e281c24d8a088073122c03b403187d600a6030800d005200c47ed8e412cce03046e6403180520184018803904163f6402793f511721f447ea883b210608cc7c5403980c200a401880c10052599c03080311b96599c2a283471b4605b42558f43117500c671c8e3f0a8a11c41a38e030156110c41f90852c0218942228e39068e380c23885451c4e00c401c84cf10e638ea055ce392cce36341a38e03082238fc2388545087638dc3b78e3b099e00c40fd82790c4a058c38e96011b4a06cc43140319c7e389c7a18582805301840148e39018200a46e280311faa52d43f5884929423f22018c02900c238e47de800d1fb60054022819904663f242278dc51f163fbc17580311646062c77b4029839e03040e785450052370408e80ab1f7e114c97e819702c622da055c00d1f8a37041198f8700623eec00681331f8900a62a280291b9602ac7f0818f096e4df47e740ab9b9604740068fed1a5e01142a2801505ba1fcc77e80cf121605b49cc80d3116100a60558545005203340ea811d10b2) (q (ReplayFast.packedGroup 6 0xb8c71086db1c3900160068029010a001401d807700f2010c0578eff011a15140da880f1a7a0d2c0068c83190a0762046c00d1fb5010e042800500ee01e4021800d1c2236540468e6680f300ec0149127234e11fc03c81812736115c31e850880f300a417b8085000a01dc03c800d029a04e203cc077000a0c6203bc0c100ee00ec0148005010a003403c80a106be0be2050c00d194e32940cd407989be11ac0068279052a4d3c0ba8f2880ef459c01dc005010a01dc01d8361001a01e46ed9013011b04742a287f280ef030403b4079801a3bfc1a38fda80ef0214002800d00763f14006891700ed00ee01482f7007501de0068e11068e399a01dc005005200ec06080612ce206040569667033901860068fc48077049c25a8085000a02940d8800d00760614030815704f2028400693cf26aa1f6c81c88c31e49018621d8353011900ee05280c7005202140028127001a02840558061033a01e42b880a3088e01dc52a924d00761db447d40a3888e13bc31f408d801a0b04046803a814300341608f152016406c9ac88790b09023658a876d16361e043bd8789162e2c64a3b8b0e80f30034160803708320a2441c81530fce4d6478d4077a4fa1cec9e88f7708b201e408c4061abaa0bc201dc2db1ced001601480a50c1e504c00280610076012417684cb099a4efc99c8373018d00ee014807706e600ea03bc02900ee0184002860f2826029401d8041052e0b743be8089277e43ba044c43d08b101de0308029000a183c052803b00820a5c16e877d05fa4efc1b9860f282643bc5ab4061800a00a43079413010a029401d80411a7a0a5c03082b52d52020413f8fc700ee220cb73870109aa1af446e84630f82054405093bb179a28f443d80a3004e1c6203bc60f052e504c0408fc706965aa469e96e70d6a59da030c0290c1e00ec14b8d3d0082001404280a500c2116421e93c5011a01dc044906e80ef02940148005007601040308459087a023430782971a7a02142f485f30cbe1c0426a846108c621ec96e815100ed028e29f92fd1a064d3c6d3408d9106183c14b941306e218fc93e8246811318fc05086fb09aa1af423081b280ef18940a48131068e09cc7ea4061805200ec1b98029007601040528085000a0224b3b863d014605442b8860f052e157c3d9941311061ebc7e387a50ac2118c230870b08ae14d407c8077023601846d28133204501de0528085036201dc0c5818f0f0e369478f4077962e01dc2518b128113183c14b8041282606042ab832d098a131cb18863f21de0382043c32d0c7d00ee05280c7000b0304014800500764b64a68843700bf023422c403b800a03d40148085014a09b402f843b007638040c382bd07922afa01dc03b037a161c2c9860f2c6e0da201dc43b0076183c044906f0c7e1d0c1d68b63298a021c3024089807659142c38593071d017e0528029010a001413680f5007628d407b8e01030e017c22c8089057a0f24177877f21f20444090405f814a00a404280f5000a09b407b860f051a017c31f40f780520294042800504da28d407a860f01ee06f45ab813708b202243b4860f28261df414b8079282257c41a841378052183c00280f700be06f207bc029010a03d400280a504da00ec30780f708b2022c04482ef026e57c4837863f0e860eb45b14137856654ea07bc02901ee0ab483740f780520014046c60f00bf0bf45ab400581ea00a43078085014a06c40468e01030e03dc00292d929a2137c23d8b570ebe13541764005805203d4052808503620234700818701ee00ec307805f06c610ec002906f0c7e1ebc39a86050e46021c5b14005810a061c70080a5036200a42b8859703f602140ea81b7000a507c8a040f78abe116404483fd0399017e307803b2c8a504c14b8fc72dce1d7c3b384d50d7a1184b1680f702ee017c110863e811b03d4014808d086e08cc22c408d805203d4046823306c50236014808d037a03d409b8198837b183c83783b10c7d0666307832508e60acc9dd408d86ca029404281b101ea00a43078621001a06642e583630abe1ddc39e86430c7e0a6c2b88005011a06dc0c5815314c6299c33883a30cf506de78682451e3d066601480f5014a02140d8803b0c1e04dc2af8a3508b20224177909717025244b738819039a06f40cc81cb06fd04de04280290c1e1cf4321863f05660cfa07ac0290c1e0b8c0e781c90052183c0db8029010a459c0e781510306087401d860f0e76155c321927d299e065c34b8089045603d43d58b01053a13d417640f5a99e0224307927d0ae21cec2ab818b02a2459c01d94130f7e51ac35c829700f212d426284f501ea2f4406491d104e204dc15d87f71136428c72c84fb2009087630781d506ea0a249e785710fb61f841f792b522c2087478c82311e09073e01480a5010a06c463a81cf06a610ec1fe83c90726062c1278a56872702140ea8abf02be3ecc9a78f04839f00ec0428029014a06c463a820b0726062c12781cf14ba14d42508459011227ea127c15502a6093c7d94393810a00a48b3860f03aa0dd41c981b7836e0a5a1c9c60f0e76155c321862d0a110dfe5048a0b093e283a1bacf0f269e3c2a1b0c00d1e4a3c54b338daa86a314742918a38839b06f44fd81cd14ad0a363ca82fd2dcd09b62a8826d06c6031a136ce490aa21d940cb873d0e6a) (ReplayFast.packedGroup 6 0x14dca7c80bf228e0e1c04b406f9f9e1b6c77e4057807e00140628dca807f00ec022803f00ae529c00a8d231f963e34051861900f5015e01f8045007601bc0348005002a10d4a5385b908b25a1402881f1125a1aa43ed87e10fce21148428b4729423f2477a8057058901be01f80450076001400a8435294e16e422c968500a2031429a8dc518e624b425b851f0e2200d4312807b1da20d74327403f808a00ec01f8005001a348468e8fcb1fbe113c0628dc7005e003c7c6806f1faa021477c815b2c9a1fec87b80f5a61a1f6c2db8191032a099c3f387f1241628da042c00f1f1a01bc7ea804b1a46001400a8167019e52a40fe844525524c1c1e886551f66040485e87dd02ca1c74570406f800a005415f403f808a00ec042804f005e00fc25b85370386214c31280f51f9a3beca50844500de211a07ac537096e214c312802f009e070c00780f500a25a94b4e8457021903d629b84b7000a15741f980f5088a3e24444937d0236229a07ac0051dea22249be8179286d00fe002801501ea34ac7eb803f115103d600280f70ab203d402896a5021b1b74337853d188d03de007802f1f923e2c36d94a111123bdc423811b23da53e42eb4085800a005406287191b8631cc01f8dc5096e14dc429924f02ce5394312403f8ab200fa041d69d00a1011671d8029010614dc25b84530122363471b83b70c9a011446440838076001404184352d0a38e2041ce39007600142ac80f5234e11fc0bd90b7273e0cd4070406fa3da1aa47c740578092560a01fd3a12352010a01dc03b1f8600ec01f8029000a015c04180f71b8202143ed87e1210a001430d92b500dd02162eb81a1010903de6e080050e72013c04287df0fa644f412d80f71226498207bc0050e7202143f090850fba3bcc05686e0810b00bcb268ef2810700ec7de83eb00ad01be80690b322d63c2a02bc03f007601bc0148fbf0122114c0428057201240446ec848b096e14dc59780452941015e2e58fbb0916015c229809101062322050c607145502167dd88c90db6213c3f793590312534c7794083908e212c42791ed10ea1f643f780831baa35446aa8726810712dc29b812b0a2a181c348406f80763f0c01f803b00523efc7e0806f1b82013c017800f1f0e3ef47dd84b70a6e070c44488531de6046c308406f9f7e3f0421e94cf000a156405080510a7a481a022c84b0c0e21d43488514807f38d401dc005007e154c01d808500de3f3c8cb8257008901be00287c5021203dc037808281ef00142a980331086213c9b790ab1f92113cb6987cf2981020e2528f8a807f00ec042803300d2001407b8fcf007e3f8422784d71182020c7c840f7800a1f1407b8f891f1a2154aa194a11f16211c2ac967e81ef03dc0378843109e4dbc7e494a11fa903de00280150ab201bc421908d2156246c2358ce9008e05ec514820b0a061314a0a883d0e661adc32a887b0fb901be019804f0fca1f648a385d700de07f414d8bc481eb1f3400240859c7e001407a8553007638dc07b8e3908e24dbc41c883f108a42145a4848727d2380c25d80852472014207bce37000a154c01984c3116a20e4af640f5807638dc71d9543081a38e2066c55308b102b6385871d05e502860bd851a810b1c448c1403b8052372c014803b0142001430d82e31b8a11c401b80852156195442196e1112d028600280371b8e370c43b8dc507f61f341768da300a212d408640858c961d82022c037000a3f3c7ec8051089e015c23892210a8620e4301884511be3bf201fcfcf1fb221dc7f0403b9b1a00a60628005800a00347a880290c1e504c04280a125560abc1b993e71a721abc01d4029800a3d3c00280850142029401f80451106186ca5480ad005201147a68ce5086a18ec6b3846101f21c049074029815a028404294a90c36029401f8045110600a40028f6b19d63dbc21a8a310c76359c2cc922708d60da476f88d51eda3d5c3988863104902b6002803f0142186c05680a5010a52a42e580af1e8e013c799821520f502be30d804511060a9c8b881fd239e458c163870702821a941cc9157047623d406f85910b4a46f4033875d08c2118c3c940ad800a00fc6d740ab886a116403d86190d86198a050c185007f0214002803f086e186ca5480a1293e313c055830506220cbc13e812d19dd02aea09803f293e137c230843729a25b743808b568143030400280a10c36385c7a78f331e8e028e0d793b0814300a404294d1000a16447a480852952534426f86c5000a00546728f47070a33b47a596931dbd02160028f45010a0bb425a80a3055e0dcc9dd85710e160284b3982628147186c05080051c2e3d1c1379222810b0214050861b000a36bc9b78839256a3d1a046c85902d9021606080a10156028c2388029000a385c79980370b02487c042808d2ba20362055c0051e9d028e30d80a108e2001470b8037010a3d1c91183ed107e014484285430e2245ac2758edf02ca447431240a1805200147a4408d8caa47fc3124085800a0aaa03cc7110cde18ba014c00d000a00a47a840778302010406680c12c6100a61f58029000a02944944029801a00147a8818522ce00a2021c4c9052d00a601483fb04d200ea014c3fb005200c401dc005124d00a61f580051e8a00a40028f4f1e9a3d2c2bb84fb107221144648f4680530fec0028edf0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x47c0929043064e1a9a078c459018a468c072c60f282610844418a86817f1a4c37b96e680ff00ec044800500fe078c01f80450c1e4aac17380e5017d01fe01d8045014600fc0448459235e183c192906f000a031405292ab05ce141c2b680e500fe468a072c03b007e02248d780a30c1e011419291a6814700ec01f8089000a46bc30780a30aaa089c3b2851703ba41bcb7382850a621a6424a8049022d028e022803b0e521cec01f8089000a028c0f194a9017f17ac51c816723ed028e022803b0e521cec39e803f0112116400280c50c1e029495580a3017e107c35e888301ca0fd40f786cd25750396394873b0c1e4aac35e8459083e47dc23094130f7a1d9c1cd8d49040a053c0f2904327e607da05fc03b014a00fc0228089000a03148d180a388b2183c95587290e7a504c210841d11064ce423387c08113011401f803b000a0294037c55d0aa601bc95280858c1e165402b406f8aba154c30792ab0a0e156421a832500de06f43ca96e70b8a0c549dc406f8c1e15642a9855d255610d4192906f0a0e15b421b82e700de01fe92291f7083e1af41d68329029e03bc085806680df15742a9860f086a0c948d14045807e00ec3079413000a02949dd863f2c76011422c80c5084210745ab86972556220c38083030ee217ac04287be808b00ec002855d0aa600fc307863f2c76015a01fc005018601bc01d860f000a0a5c03f86b705ce028c22c80c5017e09a40448b2b007e01140bc92a3221a03ca05fc03b000a01bc307829700fe0b9c0518459018a02fc21e40a38d6e15642a9855d298a548459580e501e501fe30782970c7e01fc22c80c50be6022203fc60f0aa6157492685e70a0d01be01d800500de154c307829704d2119405180f1026603dc0bc81e303d243941a8906f0bde03e403f829b0242205c72f40f78076183c14b806f04d203c409980050146119407b81ef01e60e9486d40f78076183c14b806f04d203c4099800501461df423281270aa6504c09c811f024a2e5c0d280f70e9a439434483210b7e198412485fc81ef00ec307806f0efa1194093941301ee0ecc32840f7855a00ea078c005007601bc051860f0efa119413482970aa6116409382ff28264eec31f829b0b2617a48778b2b15d20d440f181ef055a03c407b810107cd03c66b48c9b104e354a051c2690c1e0a5c2a9845928261bbc3b28555032e09541fa83f103d207bc09984772a8901fe2f780a280df001401d81270c1e0a5c03f80f108b204c403781330bd628e40f182e70d7a075c28385e920de02840a382ad02550286143883326d501be01d80f1000a183c14b81270bd601fc09881331472049408f82e70d7a504c05087350ece01bc26a869d208616fc165406f83ae078c3079413026e01bc83f836c826300ec30782970bd6504c002873b09e6141c51c85bd03de47a418793b90bde03e46b640f1807601fc173860f052e00142ac855d02661af407281f101e603c486d801b150903960b3817903d9028e07c900c80ff00ec3078297024e17ac00293bb0c7e028c22c85e90a0e01fc09840a3824e00ec307863f0b26161ca098297000a157428385e903d6156459581f101e60b7c67681df03ea4eec156934d060e470c07283e70145049e00281270aa6288a0a4d0ad068504e61ff8a38826f075c821869b00dd049e0938a23000904c63df83f307ea07a40f7934d01e60a5c3628b2a824f00ec30780050ab21574093816702f204c4359863e8263001401d855d0c1e11cc01d8005024e059c0bc8228824f00ec002855d0ab2183c093906f0c7e07c40ef813101e60a5c099c6c1165504c61d6819303b604ae874833b05d9049e2ae85590c1e07c423980470b422d8c17a822d0d5a4eea090d02b1cd2209c80a41018a861d8a07bc6e300a102fe30785ed0be62ba482f84390c7d028e1088ad701f22b2c3458513206102863de81ef147217ac176408583de28e201fcbcd007d01be67682e1028d015e5ab8697027501163d1803f8bda2ba201dc00501860114042806f005e00ec01f80050aa646bc02b82eb1f9e3bf47ec8441089e095c0ad84bb0fb61f7c3f08051108a1f4c842854329821392037c03b007e00142a991af00dd021601d803f000a03142a991af1b96015e01f82eb008a01bc042802f0142028c02b8050814700fc01d800505d6011403780850142154c007801500a21b7433780a30e22150c0dc40a39a363bdc7e48f8b073e186c16e877d0d3e46f4a958bcf0b6618940ac87fa8143013c0028257005e3bd47e480ad2c9a1f7c3f0809f8fa6421404f408580de0114002803f05d6154c0628085012201446e48da31b86371433786dd22d612ec202844f0e22150c4358863103a217c3f388450c0e1e845a4923d0eaa121c2d9853104be199a042c005018a095c6e1406f808a001401d803f0aa603140378085014a38f471c86dd0496150c050909b28ea0ce410d8b78814338e41258c4d0e9e05f413f821b16ed0216028806f807e095c71b40579df63f5c0ad8711119d011601d9173007f00fc7f0803b00ae00fc0028045086a1164b42853508a602447e7848b2942212c42788750fde4a9c15d8fd9096e14540508b2e808b015c01f803b000a011403796b51fce00bc0028fcf29422224423884f023647b443287d90fde191c9539499002a3f647c882bb0312) (ReplayFast.packedGroup 6 0x1465e4211800a3a42107c0051d2907ee0028cae83ef001474941f5800a32c20f8c0051b3107be0028e8483db001474441eb800a37fa0f4c0051d99079e0028ed283cb001475741e3800a3b6a0efc0051d6907760028eb683b7001475941d9800a3a1a0ebc0051d8907560028ec2839f00146ce41cd800a3a8a0e5c0051d5107260028e8c8387001476741b9800a3af20dbc0051d9506d60028ed48367001475241b1800a3ae20d7c0051d8d06960028e8a8347001476441a1800a3b5a0cec0051db1065e0028ebe832b00147474193800a3a720c8c0051d05063e0028e9e8317001474b4185800a3aea0bec0051d3105de0028cb282eb0014656416d800a331a0b3c0051985055e0028cc8829b001465f4143800a32a209cc005198904de0028caa8267169427e40d5863e035419841318e76485a070d4ff05da186c7e984c301c101fe9ca87e122c201fa095c01f002e03ba093c08f013a112c2458537096e1f6c3f08857294a421429485150c161834916875309ce0f3c23693c2824b1db461d4121822e047e05d811f000a0314742812502423aaa092c66d0981048600281bb2da23aa465c80150c920484060845906a637fc028876d0cd61d5c75687b515261d1c31283fd0792057c5644121800a32e400a845906a613b402882970cd60464756411fada20014754811f00a2155c06288091d09047e0028ea90eae1ddc3248ea5023e534c73d8121018a3a12090c0051d52122c0c68b1310fe2c6a08fc0051d523a9424587570eee192459e932517fd045e0028dc501763a9a08ac48b2c22231207bc0f7052d042e0df891881ff185415490c51ad607f407f410188624d2a07cc6090cd21e1207bc87d01da14aa07ac695099a03b408a852a81db133437f8296819b10d4066865881af18548638d6b05521e9c4c486410e7a1ca48ef804701ae03b2079d19911d61a7a030c04900c25b72078c75f2dcd03b686381fd131200ac12982d281cb37bc6f48dbb053e37ca06dc609054641aa064c4b52ae902fe4d1822e815f19a46e440a7806a029a054c1650b85029e150857907120272052c4bd0c99028e10990870bf5024625a82d51ef50226047840310424dba03fc545236101e617a804913462f3ca8182a50b3a16942c886a101be1a7c46e962280df168c023814300c60f8a033d4a9294e02ba030c47b0849011630d8044809f0a846db40458526453415c835b06b247da01fc60f28261aba006c61b27ce0abca09935f001900f632a88e30c4900ee8f0843f00f100a638885472cad00460b08290801f0d5c1ef8146801b41bc87293ba800b00a4006801100c2003c01e880f007600bc0028fe91f26191c3e887cf23da2114048917721663f6cb268efe807b00440068fc5014a0034008800f007600fc456816502a2135c022803d0c4900fe0308011001a00ec0148fc5002200347ed804f002200347c98fd1089e49548cb80a92a7e01fa01dc011000a00340618e408053003c00880a501d9003e01f8011001a3fb400280290aa600ec8d7800e805300ec00794a7086a019c0309495009210942359491002200140068fe31fb600a47e8848b0a6e15745fb4029802200347f18f9300a23f6c35490870589003e033802900760044002800d001e01848bb90b31fd200bc027800d002234c469a8fd11fb63bfc227815b2c9a4bd407a87fa80c300a4030400f802200340308fe9005e0044002800d001e3f447f1806f012222240678847023647b431585d6801f0044006800f1f250186008800d1b9900ee01d803f8186001201dc0670022003401f803b1f8a1c2c0088005001a0184819903d069e022201dc0670076003400880050ab204247f18091116601ba048c011001a3f444648fe280c3001401b8403002200340488fd11fb6113c238922310ee20e441f8fe3210a42cc77f815b09761d849eb84e8808b23fc7ed403f807e003400880671f8a0044002800d006e01148198061207a21dc044c8af02b619ca030c011000a0034a7791971e5e1b6c81f404581120114006800500223f6c7e888af02b6116a022c00d002200143e28061008a205c14d865528460bd47c94089801a004400294ef00fe465c7e8407f801a00447f1806f802200347e886db1dfd019e008820e807f0044002800d0aa615742ac803f1f8a0116008800d0052018423890ab107201144228dfb207e52848194061801a00447ed40458022003441f9085121e014201fc011001a399c72a8e751cde39dc72e8711069d00ee0308011800a030c01d8011007e02940028045235e28d4062860f00de1adc3d1873d0e761bac9b58ae904aa15acb7380f906160aec837869900ce0a6c24a807f05fe14c40c480490be2032404480a70fd247b4314965b1c6d02266ee8da727ee363a03fc03b002200fc0528005008a46bc51a80c500de1e8c574860f04aa1adc375830b00ce5b9c2b6873b2556079c7e3406f8c1e4aac8d78a3508b2504c9dd863f032e167c210875f0dd6220c18583092672019ca05846700560a1433040458c1e1574926806f2c75004601f803b000a02940228089014601fc30791af08b202fc06280e520de004427f91a28023116406280e520de183cb2992ab235e02fc078841f248a220c33c83a9075a09fc008831721f20692008d41301b607dc1a485270346004206dd41301b6)) (q (ReplayFast.packedGroup 6 0x19bc1114131813e36bc0b087650362368c7fe870b0f761edc1f2834103a21bac0c48685035614ba053c0a71b89049604f8130814f00f4053854b08b25b8c21e40a7813e0a4ca6780c7024a10f201ecdc91b9a09c41618dc1015e1824125809f1b5e00f4a6e91a708fe241c2b8930f1b861c2c3748001225100f604f8daf1b9a09c405781170a8a00f46e682711b92027c6d7811702c2029c6db82c31b820a4c0684271806a372a118c07b1b81088e36e86b0824b088c8aa83f9022202c4138405d80ba379c6f289211bc101760928dfd00ba37da092c125046237e2092c7570cd60492155c5370b850aa60b081e8854f351c04e429fa2023702102c2e720f908062ab873b037d04c614980c6806b092c0f48615052636341008dc70a7e00d46e280431b4601be9f08dc2806b0a4c6c680351b82185414b84b529d100d630a80351b8a010c0984035852636346398015049601bc6db80350402371c30a8161040a1abc94480fc840b0a4c6c681610402370c6e38fdd1b4508060dd824b0c2a0a5c25a801518e60a4c6c682f708ca242c2658dc501b2368c2a293551b8201bcb2e8db7006a0d2c40791a30d3e11ac1028d490a820a6c10091dd0b8d04c600a8c732c420a7c23f91a70aae04c214fd6e301410a4e05c824a84db3d144568e1683f30994799410994f229c421486b90bb607e207dc2651f11033604f80adabaa07ba04fc0bd013e0734056800d03d6042470290b3046502b604f810909ae02f412981cd216608cc1368293014712ec0ad921f042200dc3b0841727ba195441f8543210a014455c84e8813f02f414980bd036602f404a809f019a088405181e5018a07c40848ccf108e47b4017960720d2025c108825b02ca168c22486248147031404f81f1005e025405e80cd02120bfc3078221036608cc02a964d0fbe1f843e9908525da01b410886e10b4649d204fc0fb021202f4175809f02b608ca04fc0fb05d60a9c2a991af018a042405e824b046600bc05180ad2c9a06cc3ef87e100aa027a051c02f044201442a186dd01461894b52829e84bb1d948bd90930cca185c088825c81f703ec153c0bd04a503ee05e81e5054642cc084808f017a08cc0d984bb2c1254e411088631b7e03ea151c0c503e10a7e0bc8ae6853b00dc0178dc0852b130c8a191e508be4d12149c0c303d5042605e8109049d098e29d920084a30e6c3df41b58382372a031c45f022243e418980630a99067629b93de831f171433240ff833a19240da84fb24ae15c407f818e836b068c0ce8839108a4b5c17b81b484870a5c3be84cd241d03b6223865b01da14ca118c66911a5087616694ff11ad02866e38da31b862dbc312408586560c04042850720de15b405092ac837b183ca0981bd23760ba44868300837b0c0400d82cd27e6387a0a3d06f037a0e74a368147016a4daa0f8c0bd04950496245812483d302f46d741cf866e2dea0dfc8d1053628bcab987df088e428c2d7863e8363133c0d486aa8357111cb7341998eee1c4433786dd0dca06aa004c00924450576a2a9087296104beb31819920dd04569c183008103112c08a400d825e183c14b808105c60032040c15d0102219c0db415d810205740e5400d88ca00320aec4d7025e11943078297001b34f40064081825e05740f480810a1606ec51080c1039e1e1c3078297096a14fc9be81b08103288469e860f052e504c2858081101e03047e396e70e021af48fb87c102a206fc1188fdd043906fe15a821126c606ca0aec15d055e0a4a097c12f03c905760df85370186288406081f1006634f40ec815d096e4f7a0dfc243037e030412542439a7a288413141bf896e4d82097c867049e04bc11081bf0422030c0f782490c9234f406b805107fa0f24336854717be1a0a097c1bf025e08420dfc2af0182092c1248015048607340df81b3081e093caa1825103950a4e9cd824e84875aa40dfc221037e06ca0f0d363039506fe06096070495042e26b8095021505ce060824b02e607a40df860903c207342a2817f0c4a090c1c184350442178c0d941e182e607a40df816b82fe135c312816304da05aa0b9c1730182092c0f081e9037e0734a9a823282e7030412581e103d206fc1088173039a1894148c1630a8a20a20f0c17f0182092c10881e9037e1884a53862504421c7433481e103964c44431828d908a333c0d941e1a94e088426b864903c206cc3cf85b518b107a606181ee837f093c0df9189042106fe04a81e90b9624640df824e83d30a3404a81e9049e52540e6428d849e100c304908310720a3402885572a5231443858505046633fc8c781ca851b2264143c17f0c490a160d8823b16de06e2113c0c3032107a60f5810b03d100e6225803880b72fec22b8c3280b3089c1f7400b8062031a004c48b089611c429b84b7107220fc422885710ba4214462842d0a52145425684af09c60024005805900b60f3c37886a30666529422e88230ac619fa13ec1ef24c6072a13cc655279a08ca139c86d29c509c602485f084df062488f4005800a1c0a136c0050b35098e002836684bf001484e4257800a330212ac005196d094e0028eac849f0014753424b800a366a124c0051971091e0028cba848b001473e423b800a39fa119c0051cf508c60028d96845b001473c4229800a3a02110c0051d5508760028d9e842b) (q (ReplayFast.packedGroup 6 0x70cb518194807b00bc010cccf248609da003c021007a001c0e5406f813e07ba02ec7170afe18d2027cbd707d100f60f284b70006182401081eb0002023c32681b2806b11ac00f400383ca094c01a803d000608842a782ad0c2a4934285878b0c8215ac0278c5b00a1013e49081a2800700f401a8001004207ac027805d032e00bc0ee81650005017601081eb007a013c0ee8253006a00040d782371f1e5274b4d404f8c4a008400081e503d6013c0b2802f000a027414687da809f013c129824901ad013e0288001004207ac01a81e5009e12dc1a681de809f14e425b802f0f3100f6129880f0002079401081eb04a600d422884b7005e14dc0e6936f01122af442186070e161f945404035839600ae0038021801a07940b982528037025420a4007813e031a000c24b052636340038117005609c4000804f0036370414e803d013a1f848428021297e36ea010c271003604f46e0400180022f3c2b8802b00360a246e0401b84e201bc00d82bb004100b6068817900f100ae00382a9022d00866e680211b9200f46e38aa51b85008606a801e8037035400d801f886a523200dc0d5234601bca17800700de045c05e8daf02c2024c14b861f2336000406a803d006a006c010801f016e06249d5802b084a00b402580972cda4c8c3f086b922c211643dc8535286900ae30f93ab08ae108402e802b0d72043ca7d966c803f187c00f8017084a115c1e884690142218402e932324da0a2a050c6d30d721bac182919880bb21843de86bf072a0ea41014021803601bc049829704e200f4924805d002e0f44010405d80de00f404982972492006c138805d0096108413f966d04b21ae40968dc880bb00f40158ccd0043423c02e8dc68037024c14b861f233601bc138800701aa00f401a8021003607f405b8425106a59b499193ab08ae1ae4248886100ba03946f84093800e01bc08b82710002035401e8035088e509c13f88351fa613541ac82991eb2008400d85ab264616a405b819f084a1ae40d393ab027e36bc249845710c20584084805d1bd901bea54800129fe0b3430d800701aa00f401a806f0cc245742b68701255a0d6426a8835234501be05e8007287e0b34b1f80aa800712dc0ce4001800e00d40498dc501423704053806f00023edc0b2803d006a37bc06a80491bc6109421a8df5068a4b5a000c62500de371406a803d234601242b8842501b610d444680af281e00040018ded0dd2377a050c2931b1a001c0498dc5011e01bc01b80a101c20aa404e40e1880600f43ed95411b8d028601b806f000e371401e80351bde3edc0b282a6812700d46e580d5006a0a4c0498dc11b9a026e30d82cd2952457c0a28e1f002e019421291bb28161982049c00701260a4c6c68007017a04946d74093882200f414981171be2374c6ca84b702ca0a741554007817a001a037c0350caa372a003c09b00de001c1498daf012636342ab829d1b9a00d46e5862500a2182433583808127026c0378007007a371c06a80932cfa368a049cdaf097a024c6e08403006a0a4c6c68dcb0c4a373414e81530c1211449588212813701bc01a8293059a0fec46b406f817a0a4c6c68daf19b2368c01e8dc70a7e01ba003c03d006a0a4c0d880071b2631fc6408def1b520124a4a8de31bea122c04d8107030609fc05e81b5041636bc0a98a72813700f401a8def1bc6074c7db40078362001c05e8daf007a0282003c0bd01aa468c2b89495224e06c405381ab006a36bc6d1815308ae026c4788aad01c21f8c38580072a31074e5b781e883630354b3e8457224d06ae01e808f03560a846e38dcd1b4636dc25e94a71b9220b46e140079b9a02bc33584350981000e00180072a81035606a846b007a00d46e38dcb1b9a182422881b1022e092c1498d8d05520a4c6c6808f007a371c99b800701f906c623580351b9603546e68609007a371c23f8dc108060a4c6c6801518e642ac41c8cff1b460f8402140d588d6029c0f881b108fe36bc0d580d483a30c3418e827b2b7d04960d581251b8906c605381ab08d60a7a06ac03d01a906b685e831a835700d46e5829b0542557412540f19f8e03c48fb40d59b8e20546e2403d807a029e1498d8c807b027c6d78271007a092c32a94251b4600541de8dc509760a846db829301a253a46e0403d813e36bc125803d02a201d4483403d813e36bc053803d086a37040928dc50986152cab980f5006a0a7404e87610fc211ac8b091e503060354028874b07920ff42a486b717c612a40e940d5813e36bc053803d086a37040928dc509860bb404f8daf014e00f421a8dc1024a3714261854b2ae61cdc125876129ba368c171860704e21c2c6288db7008e0a7404e87db108a11bc23590a50ae615f46e18c6d002a31c463985cb011e373406a9539097e2144405826b026214b41e281ad047a28f2098c48702222f4c026943a824b058491f40a79c92027c6d796d1014e045ca2a87e3112a014413895a11b99029e00e809f1b5e5b4413880a7024a370451787e1210a04c40b08471269504c6b688dc4824b00f4639801500f5029e00e803d013e36bc6f58c89190e379c98d8230807b09c404f8daf014e0584a2a87e30fc22254842803d0aa2372402887110cde0ee48f0403d813e36bc05394550fc242148b08545024a00f413895d51b8204c46e496a500a2) (ReplayFast.packedGroup 6 0x1db408990c90986123c0e74021800606cc00d94cf044200840f280930b6a19b460682830b8250bc34286e528050086001801b001a07ac30784592d0a010c52a8005051215c40434005803600340f580af17aa0762001c003000a00dc0cb81d50042000c0028037003607b417b8003000a00dc0d9801b001a07ac0dc848b0a7e4c74205823a806f449c22b91670036003401b87a9018d00de00d91a70b1a459c0f2802b0002015c1a581b30e5e1cec31c8297096a131441e8109069a055a002c0030036183ca0980370009015e23f916700920b9416f8313060a544c10c8128800b006c3078003000a14d422c843d018a07b42a4853f03ae01640dc4005832e006c001860f008608ec00681eb000a1cec3a38a3503ae076c36e815907d603542ac817b15cd001600d80030c1e010c11d863f16ae1d540028269037100160d9801b001a07ac24584bd01024c7402a82a303d9000e1108003000a0732018c44b0916211442b847504e90016018801b001a0004063809f0d9a006c307800d03d6015c14d8005277641bc39e832480af06cc00d800d03d61bd4108403180360d2c3079413001a07aca68843709be2d5c2c6845908d611ec062805f0d860184084814d2c72205409b4003844207340018031086e1162001c049000650bc020c457084d000e12781b30092006c3108003086e137c020850b091652443eb8bfb0baa174c5a793c917f9010600d8621000601040b681390336079a020c437036616d4606866d00a215440e540378696469c2c68015107a585a018c007049d00862ac809f003600340f581cb004208040e6402180a219b42e5820c803700c400d807922ce5254000802f006e00ac0f2804100ae022401081b280af07bc020c03104a6005403c801b006e0794a4a8559216e12d40208215035e232c33a818a808300c403c9167006e07941298609003600ac0009495011e1934b0481c2806f094c0188079234e15c48b38001292a006c00a81b30082072ca508847111e00dc2ac87a90e16088412488cb023e18dc3e6866f00a100de03c83fb036600dc0f7404180f20fec0d9806f006f006c018807922ce0004017847f2d4609dc3e891ed012e05440a991e50451006e00d824f03d6030c018804922ce52548d3912708fe47240c0939b11060004033810b08ae082c9cf850923d6079496f83352826015c5ab84c50e7e1e8c5968a3d004e18940f781b316de08ca018c079039a00c40f580c30182094c0f7800102e600cc0f28077039648a40d9403180f2010400d80370442031421d81ef01ca0fec01883630466072c29a93e1036500de04a81cd00f200dc063408d83de5a8c0d9403784a606cc04f81cb0ab2000401b808f00aa5284225848b24ba211c23591ed107659f427d8233014a188c8a340798036093a020c01b049e010405381cd008207bc12980c303d6027c000908d10861f940e5807900a222ac2eb829b0776047a03cc17b0ab2172c3bb851b0219010600d81cd008207ac12782532ab608cc26483fb04f20b0c0f24041839a01040dd85cb0036093c12981cb038a03041198001023a423441f884322c21f648d9807302aa096c1328625046a0842020c1bb0b96006c020807903d6019c127407984a6189432a815f11b5019e085807703c9010600a801b077a093a00dc041039a094c03c8001003607ac06181ef05220a1a020c01b03d6030400d81eb018607bc00d81eb11aa000408e8545000e0104129801b03d6189404687d100e609940338210811b21940a5837c808301041294079803602aa020c01b03d6030c0f78041011a006c0f5816b03990106046801b03d6088403c80c303de081c21a80c103a2000400f848308f6010431d80152322090c0f081b2811b006c0f58173014206840468f8e814305cc02080c309ae0284a53801f086a18ec11381f5032607ec23d848308b216242a280c100f64644102800103161b0c16e87050e12134c242817d2c3208b2050c0c300f20304000817f014202340c840a180f20234107829103ed01e60608006803701e40e6801b00f2094c05080a90002028c1c540a9818a07b408181908143006c03c82530146028440b81ec814302a4062801b00f2094c0518001053a02fc23880a1044a076a05fc0bf02ca44040ed40bf813a1f7c3f090a3210a4dbc91680a08153027c023801b00f2094c0518179179e0bd4a2d9503054a203486080a9102e08ea054c15b15162a54251849b093e27fc2a081230539028e32a811f039a07bca2d8471014608ca03cc253017e00040178479013e072c25b8537015218940bc812100f2047a090c0bf0002001c23c802f013e072c25b8537015218940bb82550c9206cc9be81270312056ca268232817f029c00dc0bf2baa05840dd801504a609240e68211023e4ec43f090850036137ca68846b08f61b24090827c817f151405f4121896a21ba05fd5d502c2025426b8253039a02fc0008007005a00bc1768625096a02a205fc249002a10dc26f94d108f615c405f8208823f0a84108410f8a861502084c25702ce1a7a07fc43b023d0396034812103c903860c4931681b70a8401790532761035e0a18175034a07b400481c881ab07b414281da81a3291c2e98a4a815f054c0af8244815703040f540a7818a07ba050c1ed013e06e2049c00d03d603fc0f14089835e)))) (q (q (ReplayFast.packedGroup 6 0x2766a480248103222c7a8406f814228540378a1301020272050c11d014212845b68b6916d617347b78f8304c6388a050cb6716e22dd45b985cd013b3dbc2458f7e810f12745b340818a7e15147ea405f9e9203f47a5404583823f9a020c4a709422d6a012c0f511b9005e7208e371c7e03e471e400f800602f40058041235e0094a688081002e021c04e800f234600048d3800308d6017c5bd856d059a0114176400f8006027404380810082003c00591af004a5344000804b1652469c235801900be2dec36b85f1029e171430b82d080bf021402f8055205a3dbc03c9024813b005c0408041001e46bc01294d104fe23d453480df2242012c594809d0a1e0284049861911b9024e18880928143000c13f850f08b20a5c330865f08c20b3c19e809304a1027622c90f101421a4c30b87bf052e13cc07894f90359021e0018041235e0daa042ce631c4639ac72d8545023a11f202fc02f228e1f6c3ef88450fa6474c7bf94a11edd009e9149024802f000c0408041001e002c8d7802529a2000483783010c1e0fbc08a873d0536017c13f82cd22ba19842b692ad045605040de8017009a46ec23580850436009c02c80791fdd0216042929d1c7218940b18e16810b0dbc15b8e3c8103000c0078081117e0452040c003004a010400791af28d61b4c00591a70092468c24190bb28b2206c1828309060e0d040e3829701e2033c67684d301de0c8c0b7814105722c24073862480af284402b8a14801f000c02091af004a003c37683070139003e00180250102021c04280030c1e0c0483782e723461af427f91f7248a003c0a3408781020b9c8d38ab7234502060018051008246bc012808107aa02741e983d7010e2532050c24d0679027e13f90ad2d8e5062030c061149a29442e78a4880c30184068409d82764572049c30505025452012c02500830124020407d9fae01a68c08fcc804b468c00192a5235e107c02980250a1a130c189968d05d202c4296405380061d9412e80b3016a14bc298844702222b6a012c0030172000ca68809f00a62e14b0f83fd254a107c034945707220e840778025255901a6241847b003a000c1bc807d059a03ca029d1af090652ac029829b20de1234040805080a7024ca6891af254a107c235809f00a6014470b94d10002152408e8e3d2956534436e8b771882291410d85d12d8605242b6806880a70004028802f05d6027c06c965b0fbe1f8442d908500a63f5c7a4811d0591014e175809f013a151c9a58c350a8212d40298efc813b043c76f4093a9a20bac8d792a5083e120c23d809f04fe024c01681868127000c04f94d1235e23d489080df14d209fc00e9631038e1a7c14b952b049a5b1c0958093016a197415840938006597c05b408d8a9259e2045c54b098603da044c6692209021e30b818e81031d8c3b580810f2e1e3c5f440818ed62fac3ce8c5e80f300bc139407780060c2c18b81a715fd01be03b806f1432176c5234077949a286c2e88a4880df17342ea8a1680d33114520403980aa00e2033c28f287101862e685d9149d017e948800280b307e47a640578932284a01bc003295246bc28e915c8057000c26782970352587429980ed0aa20f748e3402184da3d2200dd4dd00050036003800b013e003470b809f002a3d3c1de8654801b00542a584c3001a0014000803305c6187404f802101ee121c14a8151013a1f6c422801a80430014000854b09860034ab99143013e1cdc19891012aea11ac42392a1090e006e7a8928d1e8d003604f8e16801702e40014007800e0fac7a58009817a000a003c003000e02f47ba4007813e3d22002c0bb0007001c06281ef0042006c0018009101e06cc00681eb000a0fec17f81b9263606da002c02b049e00ac01b80210036001c0018009018a10ec3079413001a07ac00594cf14aa095c2e480050b7a0e3414440378042000c00d8007018a203c0068185001606e2015c01b0006203c0d9800d03d64c6c0e640218a16006c0038003018a203c0d9800d03d600ac06b931b004208ec3c385850fea21c2010c01b0006203c01581b3001a07ac00380090a16031406b931b048e05841b180210abe183ca09829709a2134c84f90ef05364e0c385815c805700840d9848b0896006c003800300120d8c29a860f101e0614015884710e209d414b85b3096a5a5c57440218006006c40781cd0006001c21d8009299e142c0d9802b0b92211c365400983ca001c0348057022e06cc01b844b003600340f58021026a488c0048839108a0dea02bc00301fe001a01bc003000e10ec01b84d701c900de0038069022e008400d800d03d603340e540078002001c01081b3003600340f5802f00561f444238277294207bc04f81ca8057006c00681eb23da20ec51784fb053615c483740218036000c40781cc800f000400d8003101e001c01581e5039a093c0d9801b001a07ac10080550396014404688c5069a15640648846800700dc04f81b30006104400d800d03d6008440b88af0536059402b8001000e550c0978fb280af031401b40218042093a01bc0210006006c00681eb015a093a010c2210006006c00681eb0042080422b81bf28ea1d1c208843d018a022c01b83fb000a0a242b8836f09ee0b5a01bc003003600340f580210402104421e80c508ae06fc3a383fd28ea1cbc04580930bde) (ReplayFast.packedGroup 6 0x5408396e323ca1954013815107563f4201bc11d1a260054017853f006e3f24083862506ee063448040378a7e344c00a816100fe3bc40c686250c4e3bd2001c01d00260014000802f003e003c00180238046168c980802c804f15440294023800246047f74003802a00740098005000200bc00f802700be000c022959704ee5a8c7c787d1004647b429285d6804f004c00280012d4600da001c00f0b4600540098005000200bc00f81070006009c7f340378d1e1b540698d228007003c2d18005000200540098095020e00f4001802f1fda009e98085d6803b004c0028001005e1d64002800f006e0074013801300023f2468d801500de5a8c5438fd4806f00740098005000200bc01b80590fa247b49c98f8b27623f6201bc01d002600140009441005b0004017809527263f6401685d6803b009c00980050002003c8da87d123da00742d18036803b11fc893801f000a003c13f805d003900de23f80150376000401b810703e62cfa01bc02f0c4a175c9728fcf053641a401b8fec804f005400980050002007c00785711a56009c7f380611fae46d406d87d11f1e47b408385d680c3007c009800500d20002013c013000a000400f811d1a560054017800f0ae2168c7c7805f1fae05849c98545004e0a6c048961680bf003c2d1805d08fe16342cf883d25420bea00ec4570039017600793ff052e159c02e847f003e20d4991930f0921017623f9127001e0cdc22b850080b3004c00291b50001000e04d800280af087400140419662000a01fc813000500de8a98002806b01d4001402b8162000a014c0b50005009e3f1806b0fbd007e014802700a236fc21a94cf0016529c00980050002007c235802b0062389c71d93631c6d00c603c91811f9500ae71c8f8b2b2e3f22014c02700a236fc0078595294e004c00280011f223f849b18fce804f002c0078595002600140009495004e38fc7ec802f27261f7c9c88fce804f52543bb8013037646bc2af94a7001e15c4009800b004e525401b8f931c823f6c15081610051009e005800f0b2a529c21a8571004e449c71c8fd90f863e2a013c777001e004c00280010ae2151c013802f27261f8c44a942b006a000c007859500260014000802f27261f84842816109ae01e4275938b1fc21c54a128efc804f000c009800b001e16542b88e3f2856224c842960b1c06007c2358101058a054403a8e3a8027000c05e8012804b4eb466740138006001400080130172385a00eca3d0d7216c402b8041010e2d72009c003001e15c405e80131e9a00740128f4f004e3d446728015005e3d1c02a86e920d21954083802a804b003c2d18080803b000c05e8ce5002a00bc007801d1e9e0c04307858d0b3e2a1c01f84b5107a3d2c76f8f492c9a14dc3ed80311e8d007600180bd0026339400a802f001e15c400e8f4b004a009c0258591047e10947a4846b096e14dc429805f0c4a189c06c40279e66016406d402599ca0054017800f083a3d1ca50884723da4ec42eb80971e66041c92880d8803b000c05e80131e9a003c01284570842014c84780510dba19bc00e86b0804b000c05e80131e9a003c724908f010500762a196e31e91004e6728015005e003c2b894a70b2a3ccc7a793b101b61f6c130884500263d447a394a11e96007403d4013801e16547a794a71e664ec43f18805112a1f6c150843519be338c04785710c1218c431a866b00a236fca678f4b1e92550438e805d0e1a004c20484070cfe085c3e5947e80331b742f0400f8006522c05e80b9001e534400091a70092468c241842708d6115c013825b00c204740368e3704360064049807d1cc602147398ca10a8a03d4012806303fe5594b0e823900ca02cc10f80e901d6171c50f8ae480fb047471c8e410a8a333c425885d0966177c2ee406d80065344000800f017202f4a4591a7234611ac024842708ae009c030811d04b600bc03e801500de3f2407d8d13272601e400c87df1f961f4c012806d009a5592037d181007a3f6a030c0591c2e3d34015c02f04b63d247a88f47199e0154423884f23da1f6404b809900da05440b2829b023618ca013c0032346522c05e80b9001e53440008027050623d485d86df00de018408e8e1700065344000948b2346009c85d800f050623d405e86df00de018408e80df14d209fc23591a7005e3d24015805f02a2004416c80cf00ca027a015c00329a2000400780bd234e0124213806f2916468c01390bb050623d436f8061023a3d2487c827f0126037c22b802b004a3b7ca95826f0e8901be00194d12916009c8d380bd00023d3408e80730fa247b4037802f27263f5a037c00329a20004a45804904fe024c05e80df084e003c1418457234611ac8d380b9010a03d426c4027800601242138457234611ac8d3948b017a02e400794d1000201bcb6194591a8a038c2e380a116f6009c73180850a8a00ac10f8a74804f000c024842729a20004037811b00e61f448f6948b2346516400780bd2d86171c5bd80e32c62469c0508457005e4e4c0138779013a40d2037c0030092109c22b91a3234e522c05e80b9001e5344000806f0142047450a8a17143628742a2849f0bb2398c8128263207502867a68b7b0b8e053c00c808080df000c024842708ae468c8d3948b017a02e400794d100021b4c40d830b060a0c2487c85c700de)) (q (ReplayFast.packedGroup 5 0x11c2a584c3003655d477a87d102a64fd48da88a50512013412d846b0ae247948ce80dd06a9003e08e80030816003c77a805102a62ecc2a488a50fc25b5423591611f9602340b8400d800e000c02a91d5107647b40018007006600340098bb3279e28bc27d815102be0a6c2b886250c8a548c77e87c51dd5004e003800d10760154001800b0066005464a8e03002638ec17191d3023a1f548b080172cc2046466b862500a2055404640178006015401980070016474c3ea91610f9e21142a582e31c7e420c20b8e2708d6011c8f2815100ae39040988bd301c24e92009d3d300050036001800b0066006c00692291c750036a69802923da000c9e78a2f02be0a6cad58624800f0024005800300663d1c70b8055000e3d2c225800d1dbe102c7a7848b29421f1492e88471e6611ac8f692510bad00360048055000e3d2c22584bd2b12000c00580091c2e023c20191ed1076207c9e78a2f09f6056414d85710c4618943228f4e800f002c0048e1709ae000c285854b098655d4003800d108e3d440078bd3090e022a007c2010007000c0028013001638d414e800100123d147e18fbb001e3ef400a82772d461f447df91ed077a175a009c0131f7e3eec0058009000a38d47a296a30001004e00782f71f79003e0058e3500123d14002800123023eea001c00b002e0054001801f00260014000800f1c7a325471b8e3b00aa0edc08e853f118a212c43a85851c06006472091251c4e168c71f86090cd2022415d8077092e016a00cc003002e38ec71b8013000a000402a801f1c7a231442588750b0a380c42787d90a7e047423e846b0072325400a800f25da01cc71385df260e05a44008132802f00140008003001638dc00f8e3d003a3904667884d0f8e213c02a8c93192a323c00a8013001e15c408e8019224a014471385510b4603d471f8017237a182433480890eaa0f342658025048214bc020852b04ce0624701848704be032c082401d8016003c00a8003192a2a1c00f801d0842009cb71800f0006004c0028001023a38fc00f8e3d1c6e015402880711c4e16940cc8e38803b004c0028001000604740078015192a2a1c71f8e3700aa007c71e82dd1c9201440388e2700964c0a001c00308fe003c00e8013000a0004017801f0046000c23f847b001e10742358015003a007c009800500023f346898fc901f608bc16e8030800700740098005000200bc00f800f0ae2000c7e68d111a1a099c07d85a31f9e00dc7e4802d02c215141ec807f1de21f8c3ef87e1078222543e990850076013c8e940378006003c2b880050002004c024801d003e3f3407d85910b463f3c01b8fcb1a26) (q (ReplayFast.packedGroup 2 0x3e00184111e9200840a88035002100360038009000600340078f492a863d2a007c003006657549148fd4801b001c00480031f923d1c2388030800f002c0018007001a38dc08e800f1f9e1f147c4804700263f2c29f96d51dea534c0219315019e00ac0334013801a002c71b8003000e003c7e787c51f12) (ReplayFast.packedGroup 1 0x28001000e002400580030066003471c8e37295e385a006c00d0a16000c00380090016003caea811d1f92294c3e891ed17664f3c77b95d1007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34404 : (runProg 6 (evenMask 217) (s34404,get4 s34404 0) p34404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h85 h88 h99 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,Z7721,(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4910,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1658 u88 88),(R (R Z5770 u36 36) u120 120),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2697,Z6917,Z2697,Z2697⟩⟩,⟨⟨(R u72 Z180 72),Z3780,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1040 u88 88),Z5087,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u74 Z2162 74),Z6020,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2930 121),Z7063,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4156,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1368 27),Z5191,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2376 u102 102),(R (R Z6450 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3143 121),(R (R Z7342 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4492,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1516,(R Z5408 u120 120),Z1516,Z1516⟩,⟨Z2560,Z6676,Z2560,Z2560⟩,⟨Z3269,Z7483,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3578,Z7768,(R u65 Z26 65)⟩,⟨Z918,(R Z4981 u36 36),Z918,Z918⟩,⟨Z1754,(R Z5807 u120 120),Z1754,Z1754⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z287 72),Z3828,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R u44 Z2230 44),Z6088,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,(R (R Z7107 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z593 74),Z4244,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1393 91),(R Z5294 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z6475 u24 24) u88 88),Z2418,Z2418⟩,⟨Z3180,Z7384,Z3180,Z3180⟩⟩,⟨⟨Z754,(R Z4556 u36 36),Z754,Z754⟩,⟨Z1537,Z5479,Z1537,Z1537⟩,⟨Z2585,Z6744,Z2585,Z2585⟩,⟨Z3285,Z7528,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3639,Z7848,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z941 27),Z5037,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5840,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6980 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3864,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1169 u21 21) u24 24),Z5140,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨Z2299,Z6150,Z2299,Z2299⟩,⟨(R u121 Z2978 121),Z7134,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4312,Z654,Z654⟩,⟨(R u91 Z1427 91),(R Z5353 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z6494,Z2445,Z2445⟩,⟨Z3201,Z7408,Z3201,Z3201⟩⟩,⟨⟨Z781,Z4620,Z781,Z781⟩,⟨(R u27 Z1559 27),(R Z5648 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2641 u99 99),(R (R Z6819 u24 24) u88 88),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3317,(R (R Z7648 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,Z5067,Z1003,Z1003⟩,⟨(R u121 Z2096 121),(R Z5870 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7022,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4052,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5170,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R Z6302 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3089,Z7296,Z3089,Z3089⟩⟩,⟨⟨Z686,Z4424,Z686,Z686⟩,⟨(R u85 Z1493 85),Z5387,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u57 Z2490 57),Z6560,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3240,Z7447,Z3240,Z3240⟩⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨(R u91 Z1597 91),(R Z5734 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2668 u36 36),(R Z6852 u99 99),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3376,(R (R Z7679 u24 24) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R Z7738 u99 99),(R u1 Z8 1)⟩,⟨Z885,Z4929,Z885,Z885⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5775 u36 36) u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),(R Z6923 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3787,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u85 Z1073 85),Z5093,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2172 44),Z6028,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2934 121),Z7072,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4172,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5205,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),(R (R Z6455 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3155,Z7349,Z3155,Z3155⟩⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨Z1523,(R Z5413 u120 120),Z1523,Z1523⟩,⟨Z2570,Z6684,Z2570,Z2570⟩,⟨Z3273,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R Z7785 u99 99),(R u65 Z33 65)⟩,⟨Z924,Z4999,Z924,Z924⟩,⟨Z1762,(R Z5812 u120 120),Z1762,Z1762⟩,⟨Z2766,Z6948,Z2766,Z2766⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1128 85),Z5114,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2239 44),Z6109,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),(R (R Z7113 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4264,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),(R Z5307 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,(R (R Z6479 u24 24) u88 88),Z2427,Z2427⟩,⟨Z3186,Z7390,Z3186,Z3186⟩⟩,⟨⟨Z765,(R Z4568 u36 36),Z765,Z765⟩,⟨Z1541,Z5530,Z1541,Z1541⟩,⟨Z2589,Z6776,Z2589,Z2589⟩,⟨Z3296,Z7554,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3645,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z967 91),(R Z5043 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z5848 u120 120),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2806,Z6986,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u85 Z1188 85),Z5147,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2311 101),Z6168,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R Z7144 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4332 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,Z5360,Z1446,Z1446⟩,⟨(R u44 Z2454 44),Z6513,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3205,(R (R Z7428 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z789,(R Z4636 u120 120),Z789,Z789⟩,⟨(R u27 Z1566 27),(R Z5676 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u99 99),(R (R Z6825 u24 24) u88 88),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3327,(R (R (R Z7654 u24 24) u88 88) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R Z1011 u24 24),Z5073,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2112,Z5910,Z2112,Z2112⟩,⟨Z2860,Z7026,Z2860,Z2860⟩⟩,⟨⟨(R u74 Z501 74),Z4088,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1329,Z5176,Z1329,Z1329⟩,⟨(R Z2354 u38 38),(R Z6313 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3101 u108 108),Z7304,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z700,Z4444,Z700,Z700⟩,⟨Z1502,Z5391,Z1502,Z1502⟩,⟨(R u121 Z2523 121),(R Z6578 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3251,Z7451,Z3251,Z3251⟩⟩,⟨⟨(R u72 Z817 72),Z4700,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1628 u24 24),(R Z5747 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2676,Z6869,Z2676,Z2676⟩,⟨Z3384,(R (R Z7683 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,Z7756,(R u1 Z16 1)⟩,⟨Z898,Z4943,Z898,Z898⟩,⟨Z1712,(R (R Z5783 u36 36) u120 120),Z1712,Z1712⟩,⟨(R u101 Z2732 101),Z6930,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5097,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6054 u24 24) u88 88),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7083 u24 24) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4188,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5261,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R (R Z6459 u24 24) u88 88) u99 99),Z2392,Z2392⟩,⟨Z3172,Z7358,Z3172,Z3172⟩⟩,⟨⟨Z735,Z4524,Z735,Z735⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨Z2577,Z6726,Z2577,Z2577⟩,⟨Z3277,(R (R Z7509 u24 24) u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7790 u99 99),(R u1 Z38 1)⟩,⟨Z929,(R Z5014 u36 36),Z929,Z929⟩,⟨(R Z1788 u36 36),Z5816,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),Z6958,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u72 Z331 72),Z3840,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1138,Z5129,Z1138,Z1138⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6116,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2954 57),(R (R Z7117 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z630,Z4280,Z630,Z630⟩,⟨(R u27 Z1403 27),Z5318,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2433 u103 103),(R (R Z6485 u24 24) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,Z7397,Z3193,Z3193⟩⟩,⟨⟨Z772,(R Z4584 u36 36),Z772,Z772⟩,⟨Z1546,Z5587,Z1546,Z1546⟩,⟨Z2593,Z6787,Z2593,Z2593⟩,⟨Z3303,(R (R Z7637 u24 24) u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),(R Z5051 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),(R Z5853 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2819,Z6997,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3879,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1194,(R (R Z5153 u36 36) u120 120),Z1194,Z1194⟩,⟨(R u101 Z2320 101),(R (R Z6246 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7164,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,(R Z4356 u120 120),Z671,Z671⟩,⟨(R Z1472 u21 21),(R Z5376 u36 36),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u104 Z2469 104),Z6545,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3209,(R (R Z7432 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),(R Z5698 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,Z6833,Z2651,Z2651⟩,⟨Z3352,(R (R (R Z7658 u24 24) u88 88) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1018,Z5079,Z1018,Z1018⟩,⟨(R u44 Z2128 44),(R (R Z5983 u24 24) u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2880 u40 40),Z7031,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u74 Z507 74),Z4104,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1345 74),Z5182,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2359,(R (R Z6353 u24 24) u88 88),Z2359,Z2359⟩,⟨(R u57 Z3106 57),(R (R Z7332 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4460,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1506,Z5397,Z1506,Z1506⟩,⟨Z2541,Z6658,Z2541,Z2541⟩,⟨Z3260,(R Z7458 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u72 Z821 72),(R Z4716 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1642,Z5751,Z1642,Z1642⟩,⟨Z2683,Z6876,Z2683,Z2683⟩,⟨Z3430,(R (R Z7687 u24 24) u88 88),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7760,(R u65 Z21 65)⟩,⟨Z910,Z4947,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z5793,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),Z6935,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3821,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5101,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2224 44),(R Z6066 u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z7090,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4224,Z560,Z560⟩,⟨(R u91 Z1389 91),(R Z5275 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R (R Z6471 u24 24) u88 88),Z2406,Z2406⟩,⟨Z3176,(R Z7365 u99 99),Z3176,Z3176⟩⟩,⟨⟨Z740,(R Z4540 u120 120),Z740,Z740⟩,⟨Z1532,Z5462,Z1532,Z1532⟩,⟨Z2581,Z6733,Z2581,Z2581⟩,⟨Z3281,Z7516,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7835,(R u1 Z45 1)⟩,⟨Z933,Z5022,Z933,Z933⟩,⟨Z1860,(R Z5832 u120 120),Z1860,Z1860⟩,⟨Z2784,(R (R Z6976 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3859,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1147 u88 88),Z5135,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2284 37),(R (R Z6124 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),(R Z7128 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z642,Z4296,Z642,Z642⟩,⟨(R u91 Z1423 91),(R Z5342 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,(R (R Z6489 u24 24) u88 88),Z2438,Z2438⟩,⟨Z3197,(R Z7402 u99 99),Z3197,Z3197⟩⟩,⟨⟨Z776,Z4600,Z776,Z776⟩,⟨Z1551,(R Z5609 u36 36),Z1551,Z1551⟩,⟨Z2606,Z6800,Z2606,Z2606⟩,⟨(R Z3312 u120 120),(R (R Z7642 u24 24) u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,(R Z5063 u36 36),Z985,Z985⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R Z5864 u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨Z2829,(R Z7004 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z488 74),Z3883,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5159,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2339,Z6269,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7169,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z679,(R Z4384 u36 36),Z679,Z679⟩,⟨(R u85 Z1481 85),(R Z5380 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u104 Z2476 104),Z6552,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3232,Z7438,Z3232,Z3232⟩⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R u91 Z1590 91),(R Z5703 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z6845,Z2658,Z2658⟩,⟨Z3359,(R (R Z7675 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3757,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1031,Z5083,Z1031,Z1031⟩,⟨(R u74 Z2150 74),Z5992,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7054,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u74 Z511 74),Z4140,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1352 74),(R Z5187 u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2367,Z6358,Z2367,Z2367⟩,⟨(R u121 Z3136 121),(R (R Z7338 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4476 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2554,Z6664,Z2554,Z2554⟩,⟨Z3265,Z7476,Z3265,Z3265⟩⟩,⟨⟨Z830,Z4732,Z830,Z830⟩,⟨(R Z1654 u88 88),(R Z5763 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2693,Z6880,Z2693,Z2693⟩,⟨Z3446,Z7695,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7735 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z872 65),Z4914,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5771 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2698 u120 120),(R (R Z6920 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z181,Z3783,Z181,Z181⟩,⟨(R Z1041 u88 88),Z5088,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u74 Z2163 74),Z6022,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2931 121),Z7068,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4160,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z5192,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),(R (R Z6452 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3144 121),Z7343,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4496,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1518,Z5409,Z1518,Z1518⟩,⟨Z2562,Z6677,Z2562,Z2562⟩,⟨Z3270,Z7484,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7782 u99 99),(R u65 Z27 65)⟩,⟨Z920,Z4988,Z920,Z920⟩,⟨(R Z1759 u102 102),Z5808,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2760,Z6942,Z2760,Z2760⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3829,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1115,(R Z5111 u120 120),Z1115,Z1115⟩,⟨(R u44 Z2233 44),Z6092,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),(R (R Z7108 u24 24) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4248,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1395 27),(R Z5303 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,(R (R Z6476 u24 24) u88 88),Z2420,Z2420⟩,⟨Z3182,Z7385,Z3182,Z3182⟩⟩,⟨⟨Z757,(R Z4557 u36 36),Z757,Z757⟩,⟨Z1538,Z5480,Z1538,Z1538⟩,⟨Z2586,(R (R Z6767 u24 24) u88 88),Z2586,Z2586⟩,⟨Z3291,(R Z7533 u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R Z5038 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z5841,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6981 u24 24) u88 88),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3866,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R (R Z1170 u21 21) u24 24),Z5141,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u101 Z2304 101),Z6152,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z7135,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,Z4320,Z656,Z656⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2447 44),Z6496,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3202,(R (R Z7423 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨(R u27 Z1560 27),Z5661,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2642,(R (R (R Z6820 u24 24) u88 88) u99 99),Z2642,Z2642⟩,⟨Z3321,(R (R Z7649 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R Z5069 u120 120),Z1004,Z1004⟩,⟨(R u121 Z2102 121),(R Z5871 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7023,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z4056,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5172,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z6303 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3096,Z7297,Z3096,Z3096⟩⟩,⟨⟨Z687,Z4428,Z687,Z687⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨(R u57 Z2499 57),Z6562,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3241,Z7448,Z3241,Z3241⟩⟩,⟨⟨(R u72 Z814 72),Z4688,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1598 91),Z5735,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2670 u36 36),(R Z6853 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3378,(R (R Z7680 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R Z7739 u99 99),(R u1 Z9 1)⟩,⟨Z887,Z4930,Z887,Z887⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2706 37),Z6926,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3799,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u85 Z1075 85),Z5094,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u44 Z2175 44),Z6030,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2935 121),(R Z7073 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4176 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5233,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z6456 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3158,(R Z7353 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z726,Z4512,Z726,Z726⟩,⟨Z1524,Z5415,Z1524,Z1524⟩,⟨Z2571,Z6696,Z2571,Z2571⟩,⟨Z3274,(R (R Z7506 u24 24) u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3603,(R Z7786 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,(R Z5002 u36 36),Z925,Z925⟩,⟨(R Z1763 u102 102),(R Z5813 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2768,Z6949,Z2768,Z2768⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1129 85),Z5124,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2242 44),Z6110,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),(R (R Z7114 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,Z4268,Z618,Z618⟩,⟨(R u27 Z1399 27),(R Z5308 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2429 u103 103),(R (R Z6480 u24 24) u88 88),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3187,Z7391,Z3187,Z3187⟩⟩,⟨⟨Z766,(R Z4572 u36 36),Z766,Z766⟩,⟨Z1543,Z5556,Z1543,Z1543⟩,⟨Z2590,Z6777,Z2590,Z2590⟩,⟨Z3297,Z7559,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),Z5044,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),(R Z5849 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2811,Z6990,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1189 85),(R Z5149 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2313 101),Z6233,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7158,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4344,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,Z5361,Z1447,Z1447⟩,⟨(R u104 Z2463 104),Z6518,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3206,(R (R Z7429 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z790,Z4640,Z790,Z790⟩,⟨(R u27 Z1570 27),Z5677,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2647,(R (R Z6826 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3339,(R (R (R Z7655 u24 24) u88 88) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1012 u24 24),Z5074,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2117,Z5954,Z2117,Z2117⟩,⟨Z2861,Z7027,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z504 74),Z4092,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),(R Z5179 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2355 u38 38),(R Z6316 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3102 u108 108),(R (R Z7308 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z701,Z4448,Z701,Z701⟩,⟨Z1503,Z5392,Z1503,Z1503⟩,⟨(R u121 Z2525 121),(R Z6581 u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3257,(R Z7455 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u72 Z818 72),Z4704,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1631 u24 24),(R Z5748 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2677,Z6873,Z2677,Z2677⟩,⟨Z3385,(R (R Z7684 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,Z7757,(R u1 Z17 1)⟩,⟨Z901,Z4944,Z901,Z901⟩,⟨Z1732,(R (R Z5784 u36 36) u120 120),Z1732,Z1732⟩,⟨(R u101 Z2734 101),Z6931,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5098 u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2219 u108 108),(R (R Z6055 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z7084,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4192,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R Z5269 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R (R (R Z6460 u24 24) u88 88) u99 99),Z2401,Z2401⟩,⟨Z3173,Z7359,Z3173,Z3173⟩⟩,⟨⟨Z737,Z4528,Z737,Z737⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨Z2578,Z6728,Z2578,Z2578⟩,⟨Z3278,(R (R Z7510 u24 24) u88 88),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7794 u99 99),(R u1 Z39 1)⟩,⟨Z930,(R (R Z5017 u36 36) u120 120),Z930,Z930⟩,⟨Z1791,(R Z5819 u120 120),Z1791,Z1791⟩,⟨(R Z2777 u38 38),(R (R Z6971 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z332 72),Z3841,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1139,Z5131,Z1139,Z1139⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6121 u24 24) u88 88),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2955 57),Z7118,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z631,Z4284,Z631,Z631⟩,⟨(R u27 Z1404 27),Z5321,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),(R (R Z6486 u24 24) u88 88),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3194,(R (R Z7399 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z773,(R Z4588 u36 36),Z773,Z773⟩,⟨Z1547,Z5595,Z1547,Z1547⟩,⟨Z2594,Z6790,Z2594,Z2594⟩,⟨Z3306,(R (R Z7638 u24 24) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),Z5054,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z5854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2821,Z6998,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1199 u88 88),(R Z5154 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2322 101),(R (R Z6247 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7165,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z673,Z4360,Z673,Z673⟩,⟨(R Z1473 u21 21),(R Z5377 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u104 Z2470 104),Z6546,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3210,(R (R Z7433 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z803 u8 8),Z4656,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z5699,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2652,Z6837,Z2652,Z2652⟩,⟨Z3353,(R (R (R Z7659 u24 24) u88 88) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3753,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1019,Z5080,Z1019,Z1019⟩,⟨(R u44 Z2129 44),(R (R Z5984 u24 24) u88 88),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2881 u24 24),Z7032,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4108 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1347 74),(R Z5183 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2361,(R (R Z6354 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u57 Z3112 57),(R (R Z7333 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨Z1507,Z5398,Z1507,Z1507⟩,⟨Z2547,Z6660,Z2547,Z2547⟩,⟨Z3262,(R Z7460 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z822,(R Z4720 u120 120),Z822,Z822⟩,⟨Z1648,Z5752,Z1648,Z1648⟩,⟨Z2687,Z6877,Z2687,Z2687⟩,⟨Z3441,(R Z7688 u99 99),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7761,(R u65 Z22 65)⟩,⟨Z911,(R Z4948 u120 120),Z911,Z911⟩,⟨(R Z1737 u38 38),Z5796,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6936,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3823,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨(R u44 Z2226 44),Z6078,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2943 121),Z7092,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R u91 Z1390 91),(R Z5276 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R (R Z6472 u24 24) u88 88),Z2407,Z2407⟩,⟨Z3177,(R Z7368 u99 99),Z3177,Z3177⟩⟩,⟨⟨Z750,Z4544,Z750,Z750⟩,⟨Z1533,Z5474,Z1533,Z1533⟩,⟨Z2582,(R (R Z6736 u24 24) u88 88),Z2582,Z2582⟩,⟨Z3282,(R Z7522 u99 99),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3633,Z7838,(R u74 (R u65 Z63 65) 74)⟩,⟨Z934,Z5026,Z934,Z934⟩,⟨(R u104 Z1863 104),(R Z5834 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2786,(R (R Z6977 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3860,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1148,Z5136,Z1148,Z1148⟩,⟨(R u37 Z2285 37),Z6130,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),Z7131,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z643,(R Z4300 u120 120),Z643,Z643⟩,⟨(R u91 Z1424 91),(R Z5348 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,(R (R Z6490 u24 24) u88 88),Z2439,Z2439⟩,⟨Z3198,Z7405,Z3198,Z3198⟩⟩,⟨⟨Z777,(R Z4608 u120 120),Z777,Z777⟩,⟨Z1552,Z5636,Z1552,Z1552⟩,⟨Z2616,Z6801,Z2616,Z2616⟩,⟨(R Z3314 u120 120),(R (R (R Z7643 u24 24) u88 88) u99 99),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z5064,Z989,Z989⟩,⟨(R u57 Z2067 57),(R Z5865 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,(R Z7005 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z489 74),Z3884,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5161 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,Z6294,Z2341,Z2341⟩,⟨Z3052,Z7172,Z3052,Z3052⟩⟩,⟨⟨Z680,Z4404,Z680,Z680⟩,⟨(R u85 Z1482 85),Z5382,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2477,Z6554,Z2477,Z2477⟩,⟨Z3233,Z7440,Z3233,Z3233⟩⟩,⟨⟨Z810,Z4672,Z810,Z810⟩,⟨(R u91 Z1591 91),Z5705,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,Z6846,Z2660,Z2660⟩,⟨Z3372,(R (R Z7676 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨(R Z1036 u88 88),(R Z5084 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u74 Z2152 74),(R Z5993 u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2915 57),(R (R Z7056 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,⟨(R u74 Z1353 74),(R Z5188 u120 120),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2368,Z6362,Z2368,Z2368⟩,⟨(R u121 Z3137 121),(R (R Z7339 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4480,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1512,Z5403,Z1512,Z1512⟩,⟨Z2557,Z6666,Z2557,Z2557⟩,⟨Z3266,Z7477,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z859 65),Z4904,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1655,(R (R Z5764 u36 36) u120 120),Z1655,Z1655⟩,⟨(R Z2694 u120 120),Z6881,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3465,Z7696,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7736 u99 99),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4917 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5772 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2699 u120 120),Z6921,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z182,Z3784,Z182,Z182⟩,⟨(R u85 Z1069 85),Z5090,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z2164 u108 108),Z6024,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7070 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z534,Z4164,Z534,Z534⟩,⟨(R u91 Z1378 91),Z5203,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),(R (R Z6453 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3149 121),(R Z7344 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z717,(R Z4500 u120 120),Z717,Z717⟩,⟨Z1519,Z5410,Z1519,Z1519⟩,⟨Z2563,Z6678,Z2563,Z2563⟩,⟨Z3271,(R (R Z7501 u24 24) u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7783 u99 99),(R u65 Z31 65)⟩,⟨Z921,Z4989,Z921,Z921⟩,⟨(R Z1760 u102 102),Z5809,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2762,Z6943,Z2762,Z2762⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u85 Z1126 85),Z5112,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2235 44),Z6094,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),(R (R (R Z7109 u24 24) u88 88) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4252,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1396 27),Z5304,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2421,(R (R Z6477 u24 24) u88 88),Z2421,Z2421⟩,⟨Z3183,Z7386,Z3183,Z3183⟩⟩,⟨⟨Z760,(R Z4560 u36 36),Z760,Z760⟩,⟨Z1539,Z5492,Z1539,Z1539⟩,⟨Z2587,Z6768,Z2587,Z2587⟩,⟨Z3293,(R Z7536 u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z954 27),Z5039,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z5844,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2804 u102 102),Z6982,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3868,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u85 Z1186 85),(R Z5144 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2307 101),Z6162,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z7136,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z660,Z4324,Z660,Z660⟩,⟨(R u91 Z1429 91),Z5358,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),(R Z6497 u99 99),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3203,(R (R Z7424 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z784,Z4628,Z784,Z784⟩,⟨(R u27 Z1564 27),(R Z5664 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u99 99),(R (R Z6823 u24 24) u88 88),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3322,(R (R Z7650 u24 24) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5070,Z1005,Z1005⟩,⟨(R u121 Z2106 121),Z5872,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7024,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z499 74),Z4080,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z6304 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3099 u108 108),Z7301,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z691,(R Z4432 u36 36),Z691,Z691⟩,⟨Z1500,Z5389,Z1500,Z1500⟩,⟨(R u121 Z2516 121),Z6564,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3245,Z7449,Z3245,Z3245⟩⟩,⟨⟨Z815,Z4692,Z815,Z815⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R Z2673 u36 36),(R Z6854 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3380,(R (R Z7681 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3515,(R Z7740 u99 99),(R u1 Z10 1)⟩,⟨Z894,(R Z4933 u120 120),Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5779 u36 36) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),Z6927,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z187,Z3810,Z187,Z187⟩,⟨(R u85 Z1077 85),Z5095,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2179 44),Z6048,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2936 121),Z7077,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5244,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R (R Z6457 u24 24) u88 88) u99 99),Z2388,Z2388⟩,⟨Z3166,Z7356,Z3166,Z3166⟩⟩,⟨⟨Z728,(R Z4516 u36 36),Z728,Z728⟩,⟨Z1525,Z5431,Z1525,Z1525⟩,⟨Z2573,(R (R Z6719 u24 24) u88 88),Z2573,Z2573⟩,⟨Z3275,(R (R Z7507 u24 24) u88 88),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7787 u99 99),Z35⟩,⟨Z927,Z5005,Z927,Z927⟩,⟨(R Z1786 u36 36),Z5814,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2771,Z6955,Z2771,Z2771⟩⟩,⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1130 85),Z5125,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6111,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R Z7115 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4272,Z621,Z621⟩,⟨(R u27 Z1401 27),Z5310,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),(R (R Z6482 u24 24) u88 88),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3188,Z7392,Z3188,Z3188⟩⟩,⟨⟨Z770,(R (R Z4576 u36 36) u120 120),Z770,Z770⟩,⟨Z1544,Z5579,Z1544,Z1544⟩,⟨Z2591,Z6779,Z2591,Z2591⟩,⟨Z3300,(R (R Z7633 u24 24) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u91 Z971 91),(R Z5047 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z5850,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,(R Z6992 u99 99),Z2813,Z2813⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3876,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1190 85),(R Z5151 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2316 101),Z6237,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7159,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4348,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z5366,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2464,(R Z6534 u99 99),Z2464,Z2464⟩,⟨Z3207,(R (R Z7430 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨(R u27 Z1571 27),Z5678,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2648,(R (R Z6827 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3341,(R (R (R Z7656 u24 24) u88 88) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1014 u24 24),Z5076,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z2118 44),(R (R Z5981 u24 24) u88 88),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2864,Z7028,Z2864,Z2864⟩⟩,⟨⟨(R u74 Z505 74),Z4096,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1331 u10 10),Z5180,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2356,Z6325,Z2356,Z2356⟩,⟨(R Z3103 u108 108),Z7314,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z702 74),Z4452,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R Z5393 u120 120),Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R Z6598 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3258,(R Z7456 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z819,Z4708,Z819,Z819⟩,⟨Z1635,(R Z5749 u120 120),Z1635,Z1635⟩,⟨Z2681,Z6874,Z2681,Z2681⟩,⟨Z3386,(R (R Z7685 u24 24) u88 88),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7758,(R u1 Z18 1)⟩,⟨Z906,Z4945,Z906,Z906⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5786 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6932,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5099,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6056 u24 24) u88 88),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2940 121),Z7085,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4212,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),(R (R Z5273 u36 36) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,(R (R Z6469 u24 24) u88 88),Z2403,Z2403⟩,⟨Z3174,Z7360,Z3174,Z3174⟩⟩,⟨⟨Z738,Z4532,Z738,Z738⟩,⟨Z1530,Z5445,Z1530,Z1530⟩,⟨Z2579,Z6729,Z2579,Z2579⟩,⟨Z3279,(R (R Z7511 u24 24) u88 88),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7833,(R u1 Z41 1)⟩,⟨Z931,(R Z5018 u36 36),Z931,Z931⟩,⟨(R u104 Z1856 104),Z5820,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2778 u38 38),(R (R Z6972 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z3854,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1140,Z5132,Z1140,Z1140⟩,⟨Z2276,(R (R Z6122 u24 24) u88 88),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7119 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z639,Z4288,Z639,Z639⟩,⟨(R u91 Z1421 91),Z5338,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,(R (R Z6487 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3195,Z7400,Z3195,Z3195⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1549,Z5596,Z1549,Z1549⟩,⟨Z2600,Z6792,Z2600,Z2600⟩,⟨Z3309,(R (R Z7639 u24 24) u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5059,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z5857 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,Z6999,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R Z5155 u36 36),Z1254,Z1254⟩,⟨Z2325,(R (R Z6248 u24 24) u88 88),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z674,Z4364,Z674,Z674⟩,⟨(R u85 Z1475 85),(R (R Z5378 u36 36) u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2471,Z6547,Z2471,Z2471⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨Z806,(R Z4660 u120 120),Z806,Z806⟩,⟨(R u91 Z1585 91),Z5700,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2654,Z6842,Z2654,Z2654⟩,⟨Z3355,(R (R Z7673 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1029,Z5081,Z1029,Z1029⟩,⟨(R u44 Z2131 44),Z5985,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7034,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u74 Z509 74),Z4112,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1350 74),Z5184,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2362,(R (R Z6355 u24 24) u88 88),Z2362,Z2362⟩,⟨(R u57 Z3118 57),(R (R (R Z7334 u24 24) u88 88) u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨Z1509,(R Z5399 u120 120),Z1509,Z1509⟩,⟨Z2548,Z6661,Z2548,Z2548⟩,⟨Z3263,Z7474,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z823 72),Z4724,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1651,(R (R Z5757 u36 36) u120 120),Z1651,Z1651⟩,⟨Z2688,Z6878,Z2688,Z2688⟩,⟨Z3443,Z7691,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7763,(R u65 Z23 65)⟩,⟨Z913,Z4949,Z913,Z913⟩,⟨Z1752,Z5799,Z1752,Z1752⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6937 u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3824,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,Z5106,Z1112,Z1112⟩,⟨(R u44 Z2227 44),Z6082,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),Z7093,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4232,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),(R Z5281 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2411,(R (R Z6473 u24 24) u88 88),Z2411,Z2411⟩,⟨Z3178,(R Z7369 u99 99),Z3178,Z3178⟩⟩,⟨⟨Z751,Z4548,Z751,Z751⟩,⟨Z1535,Z5476,Z1535,Z1535⟩,⟨Z2583,Z6738,Z2583,Z2583⟩,⟨Z3283,Z7525,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7840,(R u65 Z64 65)⟩,⟨Z935,Z5029,Z935,Z935⟩,⟨(R (R Z1868 u99 99) u108 108),Z5837,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2797,(R (R Z6978 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3861,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨(R u37 Z2291 37),(R Z6136 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7132,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,Z4304,Z644,Z644⟩,⟨(R u91 Z1425 91),Z5349,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),(R (R Z6491 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,Z7406,Z3199,Z3199⟩⟩,⟨⟨Z778,Z4612,Z778,Z778⟩,⟨Z1553,Z5644,Z1553,Z1553⟩,⟨Z2621,Z6803,Z2621,Z2621⟩,⟨(R Z3315 u120 120),(R (R Z7646 u24 24) u88 88),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3727,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5065,Z992,Z992⟩,⟨Z2086,Z5866,Z2086,Z2086⟩,⟨Z2850,(R Z7007 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z491 74),Z3886,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5162,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,Z6296,Z2342,Z2342⟩,⟨(R u44 Z3069 44),Z7293,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z681,(R Z4408 u120 120),Z681,Z681⟩,⟨Z1483,Z5383,Z1483,Z1483⟩,⟨(R u104 Z2481 104),Z6556,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3234,Z7442,Z3234,Z3234⟩⟩,⟨⟨(R u72 Z811 72),Z4676,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1592 91),Z5707,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R Z6850 u99 99),Z2662,Z2662⟩,⟨Z3373,(R (R Z7677 u24 24) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z176,Z3775,Z176,Z176⟩,⟨(R Z1037 u88 88),Z5085,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R u57 Z2916 57),Z7057,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4148,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,(R Z5189 u120 120),Z1355,Z1355⟩,⟨Z2371,Z6364,Z2371,Z2371⟩,⟨(R u121 Z3138 121),(R (R Z7340 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z713,Z4484,Z713,Z713⟩,⟨Z1513,(R Z5404 u120 120),Z1513,Z1513⟩,⟨Z2558,Z6668,Z2558,Z2558⟩,⟨Z3267,Z7478,Z3267,Z3267⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4905,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1656 u88 88),(R Z5765 u36 36),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2695 u120 120),Z6883,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3469,Z7718,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3508,(R Z7737 u99 99),(R u1 Z7 1)⟩,⟨Z883,Z4928,Z883,Z883⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5774 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,Z6922,Z2700,Z2700⟩⟩,⟨⟨(R u72 Z184 72),Z3786,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u85 Z1070 85),(R Z5092 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2170,Z6026,Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7071,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),(R Z5204 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),(R (R Z6454 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3150 121),Z7347,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z721,Z4504,Z721,Z721⟩,⟨Z1520,(R Z5412 u120 120),Z1520,Z1520⟩,⟨Z2568,Z6682,Z2568,Z2568⟩,⟨Z3272,(R (R Z7502 u24 24) u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7784 u99 99),(R u65 Z32 65)⟩,⟨Z922,(R Z4998 u120 120),Z922,Z922⟩,⟨(R Z1761 u102 102),(R Z5811 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,(R (R Z6947 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z321 u8 8),Z3832,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1127 85),Z5113,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2236 44),Z6096,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),(R (R Z7112 u24 24) u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4256,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1397 27),Z5305,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2424,(R (R Z6478 u24 24) u88 88),Z2424,Z2424⟩,⟨Z3184,Z7387,Z3184,Z3184⟩⟩,⟨⟨Z761,(R Z4564 u36 36),Z761,Z761⟩,⟨Z1540,Z5497,Z1540,Z1540⟩,⟨Z2588,(R Z6770 u99 99),Z2588,Z2588⟩,⟨Z3294,Z7552,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3644,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z964 91),Z5042,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z5847 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6983 u99 99),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3873,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u85 Z1187 85),Z5145,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2310 101),Z6164,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R Z7141 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4328,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),(R Z5359 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,Z6509,Z2451,Z2451⟩,⟨Z3204,(R (R (R Z7425 u24 24) u88 88) u99 99),Z3204,Z3204⟩⟩,⟨⟨Z787,Z4632,Z787,Z787⟩,⟨(R u27 Z1565 27),(R Z5670 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u99 99),(R (R Z6824 u24 24) u88 88),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3326,(R (R Z7651 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3745,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1009,Z5071,Z1009,Z1009⟩,⟨(R u121 Z2109 121),(R (R Z5907 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2858 u103 103),Z7025,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4084 u36 36),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨(R Z2353 u38 38),Z6305,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3100,Z7303,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z698 74),Z4440,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1501,Z5390,Z1501,Z1501⟩,⟨(R u121 Z2519 121),(R Z6577 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3246,Z7450,Z3246,Z3246⟩⟩,⟨⟨Z816,(R Z4696 u120 120),Z816,Z816⟩,⟨Z1622,Z5737,Z1622,Z1622⟩,⟨Z2675,(R Z6855 u99 99),Z2675,Z2675⟩,⟨Z3382,(R (R Z7682 u24 24) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,Z7755,(R u1 Z11 1)⟩,⟨Z896,Z4934,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5780 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z6928,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1086 85),Z5096,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z2209,(R (R Z6053 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z7078,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R Z5258 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R (R (R Z6458 u24 24) u88 88) u99 99),Z2389,Z2389⟩,⟨Z3167,Z7357,Z3167,Z3167⟩⟩,⟨⟨Z733,Z4520,Z733,Z733⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨Z2574,(R Z6722 u99 99),Z2574,Z2574⟩,⟨Z3276,(R (R Z7508 u24 24) u88 88),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7789 u99 99),(R u1 Z36 1)⟩,⟨Z928,(R Z5013 u36 36),Z928,Z928⟩,⟨(R Z1787 u36 36),Z5815,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),Z6956,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z326,Z3839,Z326,Z326⟩,⟨(R u85 Z1131 85),(R Z5128 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6114,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R (R Z7116 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,(R Z4276 u36 36),Z622,Z622⟩,⟨(R u27 Z1402 27),Z5312,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2432 u103 103),(R (R Z6484 u24 24) u88 88),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,Z7395,Z3192,Z3192⟩⟩,⟨⟨Z771,(R Z4580 u36 36),Z771,Z771⟩,⟨Z1545,Z5584,Z1545,Z1545⟩,⟨Z2592,(R (R Z6781 u24 24) u88 88),Z2592,Z2592⟩,⟨Z3302,(R (R (R Z7634 u24 24) u88 88) u99 99),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),Z5048,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z5851,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2815,Z6996,Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3877,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1193,(R Z5152 u36 36),Z1193,Z1193⟩,⟨(R u101 Z2317 101),(R (R Z6245 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7163,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4352,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,(R Z5374 u36 36),Z1470,Z1470⟩,⟨Z2465,(R Z6536 u99 99),Z2465,Z2465⟩,⟨Z3208,(R (R Z7431 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z799 u8 8),Z4648,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),(R Z5689 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,(R (R Z6828 u24 24) u88 88),Z2649,Z2649⟩,⟨Z3351,(R (R (R Z7657 u24 24) u88 88) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1015 u24 24),(R Z5078 u36 36),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z2119 44),(R (R Z5982 u24 24) u88 88),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2870,Z7029,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z506 74),Z4100,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨Z2358,Z6334,Z2358,Z2358⟩,⟨Z3105,Z7317,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z703 74),(R Z4456 u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1505,Z5394,Z1505,Z1505⟩,⟨Z2537,Z6654,Z2537,Z2537⟩,⟨Z3259,(R Z7457 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R u72 Z820 72),(R Z4712 u120 120),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1636,Z5750,Z1636,Z1636⟩,⟨Z2682,Z6875,Z2682,Z2682⟩,⟨Z3390,(R (R Z7686 u24 24) u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7759,(R u65 Z19 65)⟩,⟨Z908,Z4946,Z908,Z908⟩,⟨(R (R Z1734 u36 36) u38 38),Z5789,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6934 u24 24) u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3820,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5100,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6064,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),(R Z7086 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4216 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R Z5274 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R (R Z6470 u24 24) u88 88),Z2404,Z2404⟩,⟨Z3175,(R Z7364 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨Z1531,Z5452,Z1531,Z1531⟩,⟨Z2580,Z6732,Z2580,Z2580⟩,⟨Z3280,Z7512,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7834,(R u1 Z42 1)⟩,⟨Z932,Z5021,Z932,Z932⟩,⟨(R u104 Z1857 104),(R Z5828 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2779 u38 38),(R (R (R Z6973 u24 24) u88 88) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3858,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1141,(R Z5134 u120 120),Z1141,Z1141⟩,⟨(R u37 Z2278 37),(R (R Z6123 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),Z7124,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z640,Z4292,Z640,Z640⟩,⟨(R u91 Z1422 91),Z5340,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2436 44),(R (R Z6488 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3196,Z7401,Z3196,Z3196⟩⟩,⟨⟨Z775,Z4596,Z775,Z775⟩,⟨Z1550,Z5606,Z1550,Z1550⟩,⟨Z2604,(R (R Z6794 u24 24) u88 88),Z2604,Z2604⟩,⟨(R Z3311 u120 120),(R (R Z7640 u24 24) u88 88),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z5062,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5863 u120 120),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2827,(R Z7003 u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5156 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z6251,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7168,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z675,Z4368,Z675,Z675⟩,⟨Z1476,(R Z5379 u36 36),Z1476,Z1476⟩,⟨(R u104 Z2475 104),Z6550,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3219,(R Z7435 u99 99),Z3219,Z3219⟩⟩,⟨⟨(R u72 Z808 72),Z4664,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1586 91),(R Z5702 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,Z6844,Z2656,Z2656⟩,⟨Z3357,(R (R Z7674 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3756,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1030,Z5082,Z1030,Z1030⟩,⟨Z2148,Z5990,Z2148,Z2148⟩,⟨(R (R Z2884 u24 24) u40 40),Z7036,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u74 Z510 74),Z4116,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1351,Z5185,Z1351,Z1351⟩,⟨Z2365,(R (R Z6356 u24 24) u88 88),Z2365,Z2365⟩,⟨(R u121 Z3132 121),(R (R Z7337 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨Z1510,Z5400,Z1510,Z1510⟩,⟨Z2553,Z6662,Z2553,Z2553⟩,⟨Z3264,Z7475,Z3264,Z3264⟩⟩,⟨⟨Z826,Z4728,Z826,Z826⟩,⟨(R Z1653 u88 88),(R Z5761 u36 36),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2689,Z6879,Z2689,Z2689⟩,⟨Z3445,Z7693,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,Z7766,(R u65 Z25 65)⟩,⟨Z914,Z4972,Z914,Z914⟩,⟨Z1753,Z5805,Z1753,Z1753⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6940,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u72 Z285 72),Z3827,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1113,Z5107,Z1113,Z1113⟩,⟨(R u44 Z2229 44),Z6086,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z7094,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4240 u120 120),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1392 91),Z5283,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,(R (R Z6474 u24 24) u88 88),Z2414,Z2414⟩,⟨Z3179,Z7383,Z3179,Z3179⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨Z1536,Z5478,Z1536,Z1536⟩,⟨Z2584,(R Z6739 u99 99),Z2584,Z2584⟩,⟨Z3284,Z7526,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7846,(R u65 Z65 65)⟩,⟨Z936,Z5033,Z936,Z936⟩,⟨(R u37 Z1885 37),(R Z5839 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6979 u24 24) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z390 72),Z3862,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1168,(R Z5138 u36 36),Z1168,Z1168⟩,⟨(R u37 Z2296 37),Z6146,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2977 121),Z7133,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z648,Z4308,Z648,Z648⟩,⟨(R u91 Z1426 91),Z5350,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),(R (R Z6492 u24 24) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3200,Z7407,Z3200,Z3200⟩⟩,⟨⟨Z780,Z4616,Z780,Z780⟩,⟨(R u27 Z1554 27),(R Z5647 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2627,(R (R Z6818 u24 24) u88 88),Z2627,Z2627⟩,⟨(R Z3316 u120 120),(R (R Z7647 u24 24) u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,Z5066,Z999,Z999⟩,⟨(R u121 Z2093 121),(R Z5869 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7008 u99 99),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u74 Z495 74),Z3891,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5163,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R Z6301 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3074,(R (R Z7295 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z685,Z4420,Z685,Z685⟩,⟨(R u85 Z1487 85),(R Z5386 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2484 u108 108),Z6558,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3239,(R Z7444 u99 99),Z3239,Z3239⟩⟩,⟨⟨(R u72 Z812 72),(R Z4680 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1596 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,(R Z6851 u99 99),Z2665,Z2665⟩,⟨Z3375,(R (R Z7678 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3778,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),Z5086,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u74 Z2161 74),Z6018,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2929 57),Z7058,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4152 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),Z5190,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,(R (R Z6449 u24 24) u88 88),Z2374,Z2374⟩,⟨(R u121 Z3142 121),(R (R Z7341 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4488,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨Z2559,Z6674,Z2559,Z2559⟩,⟨Z3268,Z7479,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),Z4906,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1657 u88 88),(R Z5767 u36 36),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2696 u120 120),(R (R Z6889 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3470,Z7719,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34404 ok34404)
