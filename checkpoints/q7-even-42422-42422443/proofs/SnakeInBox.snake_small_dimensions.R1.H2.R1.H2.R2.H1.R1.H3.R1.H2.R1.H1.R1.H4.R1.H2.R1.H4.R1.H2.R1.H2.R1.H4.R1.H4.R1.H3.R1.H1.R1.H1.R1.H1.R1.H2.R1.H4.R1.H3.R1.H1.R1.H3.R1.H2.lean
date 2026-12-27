import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s22470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16106676252) (lf 57349) (lf 57349)) (node (lf 163834346553378) (lf 1466436) (lf 163834346553378) (lf 163834346553378)) (node (lf 134155184283796) (lf 8781587017975575740452) (lf 134155184283796) (lf 134155184283796)) (lf 974935)) (node (node (lf 1269899) (lf 1008908580441292858) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 8117306057544056471560) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 8560280156475442823248) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114833121)) (node (node (lf 1253401) (lf 105564659515420) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 8560181039900245147660) (lf 4362592315) (lf 4362592315)) (lf 57731273498665) (lf 3309867)) (node (node (lf 319523) (lf 891787500996575240) (lf 319523) (lf 319523)) (node (lf 1695939) (lf 7305649324896429572116) (lf 1695939) (lf 1695939)) (lf 132507192058031) (lf 3211631))) (node (node (node (lf 1138823) (lf 1008913529518686238) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 13959618640) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 122058407919676) (lf 6376087579) (lf 6376087579)) (lf 8389615707)) (node (node (lf 1712271) (lf 1008922877850550356) (lf 1712271) (lf 1712271)) (node (lf 3825541145) (lf 8191291192222633558024) (lf 3825541145) (lf 3825541145)) (node (lf 15101305041) (lf 8781695136252470034526) (lf 15101305041) (lf 15101305041)) (lf 1144052860462170304)) (node (node (lf 32437673631771) (lf 131955623100444) (lf 32437673631771) (lf 32437673631771)) (node (lf 9371810785588751483038) (lf 7674512145478718750734) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1117024664621465828) (lf 3506491)) (node (node (lf 125906229436579) (lf 98415686483980) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 122055723565076) (lf 1695823) (lf 1695823)) (lf 16175177961) (lf 3187075))) (node (node (node (lf 2483134469) (lf 116561320181844) (lf 2483134469) (lf 2483134469)) (node (lf 417811) (lf 15838666860) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 1071971067906097220) (lf 53332555767837) (lf 53332555767837)) (lf 68727329366077)) (node (node (lf 1220629) (lf 1026943873429831776) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 5682263784414951669772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307766132963) (lf 3178765)) (node (node (lf 33537051025421) (lf 1080989266169593896) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 8781388847497343172622) (lf 1630279) (lf 1630279)) (lf 16040943843) (lf 3195211)) (node (node (lf 2751782947) (lf 936847138313863182) (lf 2751782947) (lf 2751782947)) (node (lf 13893165199) (lf 7674737332057157451802) (lf 13893165199) (lf 13893165199)) (lf 2023603) (lf 878300893584719896))) (node (node (node (lf 9597689991) (lf 1008901983371526190) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 78074452492296) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701915) (lf 120959567364166) (lf 69825498701915) (lf 69825498701915)) (lf 139104664527069)) (node (node (lf 954862087049461892) (lf 1144040762276560998) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221977629) (lf 90169349013516) (lf 35738221977629) (lf 35738221977629)) (lf 108203214755541699262988326) (lf 3490073)) (node (node (lf 10671579279) (lf 138554572636284) (lf 10671579279) (lf 10671579279)) (node (lf 7047012361) (lf 8560226076996030562318) (lf 7047012361) (lf 7047012361)) (lf 130307497500845) (lf 3342687)) (node (node (lf 89464347826474012186542088) (lf 98417297096740) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14430134419) (lf 8781695098869074690074) (lf 14430134419) (lf 14430134419)) (lf 7852564533) (lf 98965375057948)))) (node (node (node (node (lf 155655) (lf 138547794247708) (lf 155655) (lf 155655)) (node (lf 130304812884109) (lf 127555362160708) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631495) (lf 129753378816036) (lf 122609976631495) (lf 122609976631495)) (lf 2023639)) (node (node (lf 17985404941) (lf 954870336271843392) (lf 17985404941) (lf 17985404941)) (node (lf 1564823) (lf 8560136001704948105224) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 122060555403356) (lf 1843297) (lf 1843297)) (lf 17114734817)) (node (node (lf 10330428896601853558792) (lf 954858784151683100) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341791) (lf 8560226075896518934540) (lf 4228341791) (lf 4228341791)) (lf 66527500738601) (lf 3309873)) (node (node (lf 15235080355) (lf 1112503466297262088) (lf 15235080355) (lf 15235080355)) (node (lf 1794243) (lf 8117414150532183326740) (lf 1794243) (lf 1794243)) (lf 9372026984762366017742) (lf 3482023))) (node (node (node (lf 1204363) (lf 1144001176099864606) (lf 1204363) (lf 1204363)) (node (lf 130854635823246) (lf 1044949474772582480) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832853203) (lf 8707854098070271393852) (lf 14832853203) (lf 14832853203)) (lf 17114833147)) (node (node (lf 1712265) (lf 1117009268907638868) (lf 1712265) (lf 1712265)) (node (lf 12416622761) (lf 127552476479496) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 1135043461647171776)) (node (node (lf 10404368998033204142098) (lf 131956696973340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575613) (lf 7305604285601620901902) (lf 12953575613) (lf 12953575613)) (lf 1117024664621465768) (lf 3350935)) (node (node (lf 125906229469349) (lf 9395658764) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 8707854076080038838292) (lf 5436465167) (lf 5436465167)) (lf 1085498367919587536) (lf 3416479))) (node (node (node (lf 4630814725) (lf 126456924831846) (lf 4630814725) (lf 4630814725)) (node (lf 1466515) (lf 15972884590) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 15838576708) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14020088513050138345532)) (node (node (lf 46732801155093) (lf 1117015865977405536) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 8117234002149041668108) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307766132901) (lf 3293453)) (node (node (lf 51129237020685) (lf 1035923583350390830) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 936826793187901454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 68726792478821) (lf 3178833)) (node (node (lf 11745435815) (lf 16577052686) (lf 11745435815) (lf 11745435815)) (node (lf 8781650092566125265038) (lf 114359544709146) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1859795) (lf 1008889888743620632))) (node (node (node (lf 11208351879) (lf 1135002772938129454) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 6051225685288554807304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701855) (lf 130855172161606) (lf 69825498701855) (lf 69825498701855)) (lf 14093884496544902398014)) (node (node (lf 1677910023) (lf 131952939302936) (lf 1677910023) (lf 1677910023)) (node (lf 11658900736126696767540) (lf 8117414146134136815628) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 131407277777063) (lf 3277083)) (node (node (lf 14966579343) (lf 1080987067548958766) (lf 14966579343) (lf 14966579343)) (node (lf 7047094281) (lf 122055320911886) (lf 7047094281) (lf 7047094281)) (lf 8855504637150434525356) (lf 3514795)) (node (node (lf 101716168319113) (lf 11006271524) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995625029) (lf 891802890871013412) (lf 51132995625029) (lf 51132995625029)) (lf 16712114389) (lf 105562444922908)))) (node (node (node (node (lf 548883) (lf 107213927727134) (lf 548883) (lf 548883)) (node (lf 1062952877763625100) (lf 13289021510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951382) (lf 891816085010546748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1693419988264484920)) (node (node (lf 1215997190170861574) (lf 1026927930309902400) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076653869361316282518) (lf 1044909887320522760) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 193520556802128) (lf 127558247841886) (lf 193520556802128) (lf 193520556802128)) (lf 16980582625)) (node (node (lf 84122774184073) (lf 131953475354652) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 122055186694156) (lf 12953575599) (lf 12953575599)) (lf 128108608659625) (lf 3506485)) (node (node (lf 10773132748219717271556) (lf 1112511162878771208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1925259) (lf 9932668948) (lf 1925259) (lf 1925259)) (lf 9372026984762097385646) (lf 3506547))) (node (node (node (lf 1597587) (lf 1035935127954047016) (lf 1597587) (lf 1597587)) (node (lf 167130062766120) (lf 16577691740) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846151899) (lf 990900775847247940) (lf 16846151899) (lf 16846151899)) (lf 17114816747)) (node (node (lf 1812127763) (lf 1008923973604081750) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 639588117464072204) (lf 16711688377) (lf 16711688377)) (lf 59930162520133) (lf 3252619)) (node (node (lf 837756402512576650) (lf 1080987066475216926) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 8707556835206096961550) (lf 1597507) (lf 1597507)) (lf 7315742819) (lf 3506497)) (node (node (lf 125906229436549) (lf 990868890009886732) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 846761396904886298) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586) (lf 3441023))) (node (node (node (lf 10000375941) (lf 136352529481848) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 1071986465699643500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9298167940976811344076) (lf 1071978764487606340) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980598973)) (node (node (lf 83418980840616371454885892) (lf 1035953271707844708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 7674539165976971395084) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9003074085041039229092) (lf 3244303)) (node (node (lf 10478164998020038606860) (lf 131953476337716) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035941177349128326) (lf 1044913185855406094) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 200119438647396) (lf 3391829)) (node (node (lf 8486285992611741450374) (lf 936847138716516372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206733) (lf 120956614574106) (lf 15101206733) (lf 15101206733)) (lf 2007157) (lf 1116999920173121560))) (node (node (node (lf 7305658333200028598407) (lf 954870335466537012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516135) (lf 7674539163777948139528) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 8560289158177139441734) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17114718399)) (node (node (lf 10671562903) (lf 1008893184392282140) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021045) (lf 9395798028) (lf 139100906021045) (lf 139100906021045)) (lf 131407143297191) (lf 3522847)) (node (node (lf 1581215) (lf 1117024664285020260) (lf 1581215) (lf 1581215)) (node (lf 876611) (lf 8560280120191559106574) (lf 876611) (lf 876611)) (lf 1957999) (lf 3408231)) (node (node (lf 828755251310133384) (lf 891816085010481203) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544308438262509879316) (lf 1071946878650187812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549813) (lf 117660831105052)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 1062958375723958342) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 108864268189756) (lf 1794139) (lf 1794139)) (lf 1121531563521933496)) (node (node (lf 11745353871) (lf 1135014321366990912) (lf 11745353871) (lf 11745353871)) (node (lf 8120639541) (lf 8191246156226359771144) (lf 8120639541) (lf 8120639541)) (node (lf 15101321425) (lf 130857453863016) (lf 15101321425) (lf 15101321425)) (lf 16712081633)) (node (node (lf 101715094446217) (lf 1135009369000722460) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 8560280119092047478796) (lf 17114325179) (lf 17114325179)) (lf 136905372803301) (lf 3473719)) (node (node (lf 95119098552483) (lf 1071955126732570632) (lf 95119098552483) (lf 95119098552483)) (node (lf 15906611405) (lf 8707754996888236507156) (lf 15906611405) (lf 15906611405)) (lf 132507192107217) (lf 3424633))) (node (node (node (lf 872488965) (lf 102266125246522) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 15570722920) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 13959299140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 10403111059) (lf 131955758227542) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 8117206980551277395980) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 57731139018789) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 7084360464600666636328) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728707) (lf 7674584203072756809742) (lf 1728707) (lf 1728707)) (lf 876643) (lf 3227973)) (node (node (lf 8412526037914533249156) (lf 1071955127001006092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966989007) (lf 891797393312874522) (lf 14966989007) (lf 14966989007)) (lf 2007251) (lf 711652313336627224))) (node (node (node (lf 1006706695) (lf 878300895061114926) (lf 1006706695) (lf 1006706695)) (node (lf 134702859493557) (lf 5682236760618164142088) (lf 134702859493557) (lf 134702859493557)) (node (lf 1135028616763703500) (lf 8191291226307494019142) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 16980549821)) (node (node (lf 810731505810817156) (lf 1144039662764933220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723839311931) (lf 8707556834106585333772) (lf 68723839311931) (lf 68723839311931)) (lf 1099008067021611172) (lf 3227925)) (node (node (lf 52228882915343) (lf 131955758039126) (lf 52228882915343) (lf 52228882915343)) (node (lf 7047012421) (lf 8707754993589701623822) (lf 7047012421) (lf 7047012421)) (lf 132507057823917) (lf 3277149)) (node (node (lf 2751766537) (lf 936847139119169562) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 130852219371546) (lf 5839167571) (lf 5839167571)) (lf 8121131061) (lf 92368305192988))) (node (node (node (lf 11342651529) (lf 1135014320561684532) (lf 11342651529) (lf 11342651529)) (node (lf 1564857) (lf 6936714436824497684488) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 122059750096976) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 131952669949980) (lf 10671546503) (lf 10671546503)) (node (lf 864795044787683500) (lf 7674737324360576057356) (lf 864795044787683500) (lf 864795044787683500)) (lf 9076870067985174806694) (lf 3375401)) (node (node (lf 1843393) (lf 806234502379896840) (lf 1843393) (lf 1843393)) (node (lf 1679555) (lf 7674539170375017906196) (lf 1679555) (lf 1679555)) (lf 13503516619794991923246) (lf 3244397)) (node (node (lf 1044936279962452104) (lf 114361222430788) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134155184283858) (lf 8781541981979301953572) (lf 134155184283858) (lf 134155184283858)) (lf 9298276040562678857908) (lf 125357412614172))))) (node (node (node (node (node (lf 155653) (lf 16107724828) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 974916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 120957285662756) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 1155085) (lf 1008913531397734458) (lf 1155085) (lf 1155085)) (node (lf 1466535) (lf 8191093033839028895752) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 8707854109065387671632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17114833089)) (node (node (lf 31337759285257) (lf 116559775957020) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 8707754992490189996044) (lf 4362592303) (lf 4362592303)) (lf 8121032807) (lf 3326251)) (node (node (lf 811043) (lf 936823494652878856) (lf 811043) (lf 811043)) (node (lf 1794255) (lf 90169885884436) (lf 1794255) (lf 1794255)) (lf 140203907735759) (lf 3285391))) (node (node (node (lf 1204359) (lf 1026927928028200990) (lf 1204359) (lf 1204359)) (node (lf 131404458745999) (lf 16577593424) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586587) (lf 127555966140476) (lf 6107586587) (lf 6107586587)) (lf 8389615675)) (node (node (lf 1155209) (lf 1026937276360065108) (lf 1155209) (lf 1155209)) (node (lf 8120639529) (lf 8560226073697495678984) (lf 8120639529) (lf 8120639529)) (node (lf 1843421) (lf 8781713150650979549278) (lf 1843421) (lf 1843421)) (lf 1144052860462039232)) (node (node (lf 32437539397651) (lf 1008923970718318620) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 81373390077966) (lf 1581121) (lf 1581121)) (lf 9150666052579048063144) (lf 3178813)) (node (node (lf 99517413531813) (lf 76973800456204) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 127553281785876) (lf 5436465223) (lf 5436465223)) (lf 132507057856721) (lf 3219847))) (node (node (node (lf 4630618117) (lf 117659288035414) (lf 4630618117) (lf 4630618117)) (node (lf 1482931) (lf 16577822828) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 14764703812) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 1035951072684589152) (lf 29138736029715) (lf 29138736029715)) (node (lf 105016045559963) (lf 6936642381429482881036) (lf 105016045559963) (lf 105016045559963)) (lf 128108474425509) (lf 3195149)) (node (node (lf 51129237069837) (lf 1117024660258488360) (lf 51129237069837) (lf 51129237069837)) (node (lf 6912860231) (lf 846754799835119630) (lf 6912860231) (lf 6912860231)) (lf 16846282987) (lf 3244363)) (node (node (lf 6912548903) (lf 9529876494) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 108861986488346) (lf 16040845519) (lf 16040845519)) (lf 2056419) (lf 837753102903230488))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 8559928836122088685576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690034719) (lf 122059079008326) (lf 53332690034719) (lf 53332690034719)) (lf 139104127525053)) (node (node (lf 954862087250813060) (lf 136355549569144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723839311925) (lf 8117306059743079727116) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777123) (lf 3522841)) (node (node (lf 12819095707) (lf 139654084264062) (lf 12819095707) (lf 12819095707)) (node (lf 7047094341) (lf 8707800029585975410702) (lf 7047094341) (lf 7047094341)) (lf 139104127393965) (lf 3375457)) (node (node (lf 92919941079177) (lf 891802890870874148) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 8781713113267584204826) (lf 14698569875) (lf 14698569875)) (lf 7852433461) (lf 107214463729692)))) (node (node (node (node (lf 286727) (lf 138551552344092) (lf 286727) (lf 286727)) (node (lf 103365704188044) (lf 130853897093188) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211661586583) (lf 130852890460196) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988264583272)) (node (node (lf 147336437276676) (lf 963877535526600768) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023615) (lf 891787497708224520) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 127558113624156) (lf 53332690051153) (lf 53332690051153)) (lf 17114734785)) (node (node (lf 1261038683667218440) (lf 131953072652316) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341883) (lf 8707800028486463782924) (lf 8523341883) (lf 8523341883)) (lf 7047258153) (lf 3326257)) (node (node (lf 1351717) (lf 9127223304) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 8707709960891962720276) (lf 1925315) (lf 1925315)) (lf 9372026984762366017710) (lf 3359091))) (node (node (node (lf 1335435) (lf 1144021518340046878) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1062963873282097232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846135515) (lf 8781641074365243818044) (lf 16846135515) (lf 16846135515)) (lf 16980599019)) (node (node (lf 114358739894408) (lf 1135023663659057236) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416622745) (lf 129751499767816) (lf 12416622745) (lf 12416622745)) (lf 15772442787) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 136355548954652) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1581247) (lf 7674539167076483022862) (lf 1581247) (lf 1581247)) (lf 1117024664621449384) (lf 3375425)) (node (node (lf 125905424130181) (lf 12013633548) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989319) (lf 7305649328194964455450) (lf 6375989319) (lf 6375989319)) (lf 1007733) (lf 3539325))) (node (node (node (lf 9463472261) (lf 16107536523) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 16577839214) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 15972810820) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14020088509751603462204)) (node (node (lf 46732801187861) (lf 1135030260728823904) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 6936669403027247153164) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134705812644005) (lf 3326221)) (node (node (lf 51131384569877) (lf 131953073684526) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 9530015758) (lf 127008023044231) (lf 127008023044231)) (lf 200118431989860) (lf 3211601)) (node (node (lf 15503532199) (lf 1044933529370951694) (lf 15503532199) (lf 15503532199)) (node (lf 1712209) (lf 8117504225823265783834) (lf 1712209) (lf 1712209)) (lf 1859763) (lf 1008913529116033048))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 6936669400828223897608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 8191345269503022563398) (lf 69825364451415) (lf 69825364451415)) (lf 17114816751)) (node (node (lf 5838675991) (lf 1080959578281459736) (lf 5838675991) (lf 5838675991)) (node (lf 11658900734477227950108) (lf 8560136003903971360780) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 128108608413863) (lf 3293467)) (node (node (lf 14966841503) (lf 1135039059170656302) (lf 14966841503) (lf 14966841503)) (node (lf 745551) (lf 127552879132686) (lf 745551) (lf 745551)) (lf 9298240007368015970476) (lf 3539297)) (node (node (lf 128105521160357) (lf 11006828580) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327672045637) (lf 936838887815807012) (lf 64327672045637) (lf 64327672045637)) (lf 16712114357) (lf 107215269134364)))) (node (node (node (node (lf 548899) (lf 783713205909569566) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 13288529990) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 12617023548) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114409)) (node (node (lf 1216014782356905990) (lf 1035935129564659776) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362543157) (lf 7674737322161552801800) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212113) (lf 129757271130206) (lf 123710025212113) (lf 123710025212113)) (lf 16980582593)) (node (node (lf 10268893321) (lf 1116991671687872540) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 127552744914956) (lf 17114341567) (lf 17114341567)) (lf 136905372803303) (lf 3522869)) (node (node (lf 10773348921001831055364) (lf 1044933528968298504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226382986) (lf 1044916484390289428) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 9372022478413690945710) (lf 3252619))) (node (node (node (lf 1597603) (lf 131954482937896) (lf 1597603) (lf 1597603)) (node (lf 20401471528) (lf 14899634270) (lf 20401471528) (lf 20401471528)) (node (lf 14967070875) (lf 999907975236206660) (lf 14967070875) (lf 14967070875)) (lf 17114816731)) (node (node (lf 10134659219) (lf 1008923977362178134) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 7305550241306580729868) (lf 12416524441) (lf 12416524441)) (lf 59930162520101) (lf 3318163)) (node (node (lf 981871590588432522) (lf 131952939434024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 565315) (lf 6936714440123032567822) (lf 565315) (lf 565315)) (lf 8255283307) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 1044912086343639052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989263) (lf 103364428267546) (lf 6375989263) (lf 6375989263)) (lf 2023669) (lf 9328680988))) (node (node (node (lf 11074117765) (lf 138551552737404) (lf 11074117765) (lf 11074117765)) (node (lf 93091568007182266614972436) (lf 1112519965682810988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008927827197329612) (lf 1071984262045827140) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 139105067180253)) (node (node (lf 83418980840616371656237060) (lf 131956697751652) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1548349) (lf 84671790792716) (lf 1548349) (lf 1548349)) (lf 1062977070778040484) (lf 3260687)) (node (node (lf 1302559) (lf 864793394579767354) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 1071934784022282254) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104127639781) (lf 3490133)) (node (node (lf 1384489) (lf 9932529684) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 122056126218266) (lf 16174948557) (lf 16174948557)) (lf 8389599349) (lf 1135014318682636312))) (node (node (node (lf 1122313) (lf 1008913530995081268) (lf 1122313) (lf 1122313)) (node (lf 516119) (lf 84671522357256) (lf 516119) (lf 516119)) (node (lf 105785658228184424664121374) (lf 8707908146763358076998) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114587327)) (node (node (lf 14429659287) (lf 131951998779420) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138605) (lf 990868890010025996) (lf 106115557138605) (lf 106115557138605)) (lf 9076870068535266394310) (lf 3195173)) (node (node (lf 1843359) (lf 1466487) (lf 1843359) (lf 1843359)) (node (lf 876635) (lf 8781695092272004923406) (lf 876635) (lf 876635)) (lf 61029808201775) (lf 3457383)) (node (node (lf 1044936279962468516) (lf 1044938479656304700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308434414017740820) (lf 7674737337554715590692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443547861) (lf 123154631229468)))) (node (node (node (node (lf 1204357) (lf 954870333990141982) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 1071965574978715718) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 8781541995173441486908) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 7600842271574514024582) (lf 1144021520621748288) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543145) (lf 8560181037701221892104) (lf 4362543145) (lf 4362543145)) (node (lf 15101321425) (lf 130857722298476) (lf 15101321425) (lf 15101321425)) (lf 16712081601)) (node (node (lf 12416393353) (lf 954868679756480540) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 8781641047976964751372) (lf 12819226783) (lf 12819226783)) (lf 132506789388457) (lf 3506487)) (node (node (lf 99517145063587) (lf 806222408020246540) (lf 99517145063587) (lf 99517145063587)) (node (lf 14832738445) (lf 8781541973183208931348) (lf 14832738445) (lf 14832738445)) (lf 16175194345) (lf 3449251))) (node (node (node (lf 2483101701) (lf 105564660129856) (lf 2483101701) (lf 2483101701)) (node (lf 434227) (lf 16577790056) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 990906273405468740) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 1117010368419266646) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8559928838321111941132) (lf 1531963) (lf 1531963)) (lf 64328745918533) (lf 3178761)) (node (node (lf 15944730714125) (lf 1080962877890134056) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 90169483231246) (lf 1859779) (lf 1859779)) (lf 16040960235) (lf 3342661)) (node (node (lf 8412526040113556504708) (lf 806234502782550030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730831) (lf 936833390257668122) (lf 16040730831) (lf 16040730831)) (lf 2007219) (lf 756688309610414104))) (node (node (node (lf 1543626759) (lf 837765197531136046) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 6051171642093026263048) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232471756) (lf 8560226107782356140102) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16980484317)) (node (node (lf 954846693886673028) (lf 131956831969382) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064504349) (lf 738667309266403340) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3277077)) (node (node (lf 10551960982613777399830) (lf 131956429127776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4765294601) (lf 8781541969884674048014) (lf 4765294601) (lf 4765294601)) (lf 139104396091565) (lf 3342685)) (node (node (lf 7046766629) (lf 10335182874) (lf 7046766629) (lf 7046766629)) (node (lf 14430150867) (lf 8560280126788628873242) (lf 14430150867) (lf 14430150867)) (lf 8389566565) (lf 11543863324))) (node (node (node (lf 756688309476966532) (lf 864793392365174842) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515687) (lf 7305649318299359805448) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 127557308317776) (lf 140202699579551) (lf 140202699579551)) (lf 9408965512754617893054)) (node (node (lf 14429708439) (lf 95669054717980) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898730676) (lf 108861046964236) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1908841) (lf 3162411)) (node (node (lf 123158188507288) (lf 98415418048520) (lf 123158188507288) (lf 123158188507288)) (node (lf 1794253) (lf 84672327663636) (lf 1794253) (lf 1794253)) (lf 13503584176538449985582) (lf 3309933)) (node (node (lf 163831125229602) (lf 114357195898948) (lf 163831125229602) (lf 163831125229602)) (node (lf 120960574963860) (lf 114360215797796) (lf 120960574963860) (lf 120960574963860)) (lf 991351) (lf 126453166161948))))) (node (node (node (node (node (lf 286725) (lf 136348770959388) (lf 286725) (lf 286725)) (node (lf 130304812884133) (lf 2023492) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232641470535) (lf 122056797306916) (lf 52232641470535) (lf 52232641470535)) (lf 2089207)) (node (node (lf 147336437276676) (lf 1116999922454822970) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466519) (lf 846751501300236296) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 8707908152260916215888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17114800369)) (node (node (lf 1261021641035644936) (lf 16107536412) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592287) (lf 114358605185036) (lf 4362592287) (lf 4362592287)) (lf 7047274537) (lf 3178801)) (node (node (lf 11208532131) (lf 936847137911209992) (lf 11208532131) (lf 11208532131)) (node (lf 1925327) (lf 846758098370002964) (lf 1925327) (lf 1925327)) (lf 140203907735727) (lf 3309935))) (node (node (node (lf 1335431) (lf 131954482855966) (lf 1335431) (lf 1335431)) (node (lf 104465350049934) (lf 990906279244038224) (lf 104465350049934) (lf 104465350049934)) (node (lf 8255135771) (lf 129754989428796) (lf 8255135771) (lf 8255135771)) (lf 8523833435)) (node (node (lf 14026907785) (lf 1035944475614822484) (lf 14026907785) (lf 14026907785)) (node (lf 8120639513) (lf 120955406614536) (lf 8120639513) (lf 8120639513)) (lf 1843409) (lf 1144052859925168320)) (node (node (lf 50031738724379) (lf 1144031961552699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592317) (lf 6936669404126758780942) (lf 4362592317) (lf 4362592317)) (lf 1080992019110461608) (lf 3277117)) (node (node (lf 95119098552453) (lf 891811141905858572) (lf 95119098552453) (lf 95119098552453)) (node (lf 6376005711) (lf 129752305074196) (lf 6376005711) (lf 6376005711)) (lf 16175177937) (lf 3375485))) (node (node (node (lf 2483200005) (lf 117660831809622) (lf 2483200005) (lf 2483200005)) (node (lf 1532083) (lf 15972810803) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 14898937924) (lf 68725718556701) (lf 68725718556701)) (lf 14020088513050675347516)) (node (node (lf 29139004497941) (lf 131956428505155) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 666609715228344332) (lf 138001394393243) (lf 138001394393243)) (lf 130307497681061) (lf 3244301)) (node (node (lf 51131384569883) (lf 1135039058768003112) (lf 51131384569883) (lf 51131384569883)) (node (lf 6912925767) (lf 103363622961166) (lf 6912925767) (lf 6912925767)) (lf 1126030764565946594) (lf 3293515)) (node (node (lf 3154436131) (lf 12013649934) (lf 3154436131) (lf 3154436131)) (node (lf 14966972559) (lf 8707755000186771390490) (lf 14966972559) (lf 14966972559)) (lf 2056403) (lf 864774700667502616))) (node (node (node (lf 11208302727) (lf 131954482987054) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 7674512142180183867400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 127556637229126) (lf 69825498701911) (lf 69825498701911)) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 138554572824700) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 7305757406889440149516) (lf 68723839311901) (lf 68723839311901)) (lf 128108608643271) (lf 3162395)) (node (node (lf 14966579355) (lf 1080966176827719726) (lf 14966579355) (lf 14966579355)) (node (lf 5436383241) (lf 8781587005880947834894) (lf 5436383241) (lf 5436383241)) (lf 9298240007368016167116) (lf 3440993)) (node (node (lf 128104447402149) (lf 891802894159364132) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 846766894463025188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980582645) (lf 102263909990428)))) (node (node (node (node (lf 548871) (lf 139647305891868) (lf 548871) (lf 548871)) (node (lf 129753983254668) (lf 936857586157355078) (lf 129753983254668) (lf 129753983254668)) (node (lf 122609976533143) (lf 8707863092075386617892) (lf 122609976533143) (lf 122609976533143)) (lf 1693419988264583224)) (node (node (lf 918828891447050372) (lf 1008911878976176192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1368215) (lf 936823494653018120) (lf 1368215) (lf 1368215)) (node (lf 193520556818524) (lf 129757136912476) (lf 193520556818524) (lf 193520556818524)) (lf 17114603713)) (node (node (lf 1261038683667202056) (lf 837768490630152220) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8523341855) (lf 8781587004781436207116) (lf 8523341855) (lf 8523341855)) (lf 8121032745) (lf 3391797)) (node (node (lf 55528894275619) (lf 12013600776) (lf 55528894275619) (lf 55528894275619)) (node (lf 1925339) (lf 891794094777991188) (lf 1925339) (lf 1925339)) (lf 8855513644349823500462) (lf 3391859))) (node (node (node (lf 1597579) (lf 878307491728326696) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 14764703795) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853147) (lf 936857579513495620) (lf 14832853147) (lf 14832853147)) (lf 16980599003)) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 130851011411976) (lf 16711622837) (lf 16711622837)) (lf 8634112179769926238370) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 131952939352094) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1581245) (lf 84671925010446) (lf 1581245) (lf 1581245)) (lf 1925227) (lf 3408193)) (node (node (lf 125906229502117) (lf 9396215820) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 90170288537626) (lf 7449731143) (lf 7449731143)) (lf 1007715) (lf 3359103))) (node (node (node (lf 10000343173) (lf 16107536451) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 1062977067421630568) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218709) (lf 1044956066809086020) (lf 139103322218709) (lf 139103322218709)) (lf 16980599021)) (node (node (lf 83417800140907063963435012) (lf 1144037459983581280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 693631312992616460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134706081079461) (lf 3162383)) (node (node (lf 51131384569869) (lf 837768498280611892) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 990869989521653774) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 200119438647402) (lf 3293521)) (node (node (lf 11745419399) (lf 1062947927880466446) (lf 11745419399) (lf 11745419399)) (node (lf 6510223439) (lf 8707800036183045177370) (lf 6510223439) (lf 6510223439)) (lf 1728691) (lf 1026927927625547800))) (node (node (node (lf 13355901063) (lf 878304193998700596) (lf 13355901063) (lf 13355901063)) (node (lf 516153) (lf 693629113969360904) (lf 516153) (lf 516153)) (node (lf 69825364451359) (lf 8707854103567829532742) (lf 69825364451359) (lf 69825364451359)) (lf 17114816735)) (node (node (lf 5838725143) (lf 954849988058529820) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187765) (lf 891789696731480076) (lf 106115557187765) (lf 106115557187765)) (lf 131407143526599) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 1080987070099095636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876623) (lf 129751902421006) (lf 876623) (lf 876623)) (lf 9298226494919463764140) (lf 3391845)) (node (node (lf 128104447385737) (lf 990882084149420068) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132995510293) (lf 11006410788) (lf 51132995510293) (lf 51132995510293)) (lf 16980549861) (lf 116557561364508)))) (node (node (node (node (lf 9518817198302440767492) (lf 837756401438113822) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 385039) (lf 16577511494) (lf 385039) (lf 385039)) (node (lf 1108007568553853078) (lf 1044938474622844988) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905641238713)) (node (node (lf 1216014783430647814) (lf 131954483134528) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639465) (lf 108860778528776) (lf 3825639465) (lf 3825639465)) (node (lf 15101321437) (lf 130856782774366) (lf 15101321437) (lf 15101321437)) (lf 16980517089)) (node (node (lf 10268876937) (lf 1135006070465789980) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 129751768203276) (lf 12819325103) (lf 12819325103)) (lf 132506789404841) (lf 3359031)) (node (node (lf 10773348927598900822020) (lf 1112516660436992008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832771277) (lf 1071938082557165588) (lf 14832771277) (lf 14832771277)) (lf 132507192107241) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 1116999921246863400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 20401618990) (lf 14899142750) (lf 20401618990) (lf 20401618990)) (node (lf 14698569883) (lf 1044943972181000260) (lf 14698569883) (lf 14698569883)) (lf 17114816699)) (node (node (lf 10403094675) (lf 1026938375871692886) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 7674485122781442850828) (lf 16711622825) (lf 16711622825)) (lf 59930430971973) (lf 3514795)) (node (node (lf 981886983952621706) (lf 8412499016312405999656) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 581699) (lf 738668408778031118) (lf 581699) (lf 581699)) (lf 893035) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 1044933529236733964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 8117414153830718210074) (lf 7449731087) (lf 7449731087)) (lf 2056437) (lf 105562444947520))) (node (node (node (lf 11074183301) (lf 139649520590974) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 7674476113383164837896) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520916) (lf 114362497499206) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980549869)) (node (node (lf 117108257235091) (lf 1117018065000661092) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026805) (lf 8117261023746805940236) (lf 35738222026805) (lf 35738222026805)) (lf 1099005867797004452) (lf 3293455)) (node (node (lf 17044242358287) (lf 131953878990906) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466157489704943750) (lf 108861181181966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091621) (lf 3359063)) (node (node (lf 2751782949) (lf 9933086740) (lf 2751782949) (lf 2751782949)) (node (lf 16175079633) (lf 127553684439066) (lf 16175079633) (lf 16175079633)) (lf 8121131109) (lf 86870746972188))) (node (node (node (lf 2751668233) (lf 131954483036212) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123072213014) (lf 8191047997842755108872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195679) (lf 8781713137456840015942) (lf 123710025195679) (lf 123710025195679)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 1144001175226662940) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472885) (lf 1044912086343778316) (lf 139101174472885) (lf 139101174472885)) (lf 9076870068535266394278) (lf 3227941)) (node (node (lf 1581209) (lf 806221308240166920) (lf 1581209) (lf 1581209)) (node (lf 1486246157188972610) (lf 6936669407425293664276) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13503584176538450182222) (lf 3178861)) (node (node (lf 1044928033423917192) (lf 108863664209988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785941) (lf 108862657576996) (lf 121510330785941) (lf 121510330785941)) (lf 16443547829) (lf 123158389325852)))) (node (node (node (node (lf 1335429) (lf 963877533244899358) (lf 1335429) (lf 1335429)) (node (lf 4228243471) (lf 13959299123) (lf 4228243471) (lf 4228243471)) (node (lf 6241869851) (lf 114361826410556) (lf 6241869851) (lf 6241869851)) (lf 8523849851)) (node (node (lf 1171597) (lf 963886881576763476) (lf 1171597) (lf 1171597)) (node (lf 4362543129) (lf 8781541966586139164680) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 8560289170271767347292) (lf 1843423) (lf 1843423)) (lf 16175079617)) (node (node (lf 828746454143238280) (lf 131954280759324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 8781695091172493295628) (lf 17114325167) (lf 17114325167)) (lf 136904835899561) (lf 3522871)) (node (node (lf 125905424130211) (lf 806234502648332300) (lf 125905424130211) (lf 125905424130211)) (node (lf 15906480269) (lf 114359142055956) (lf 15906480269) (lf 15906480269)) (lf 132507192074449) (lf 3506553))) (node (node (node (lf 4630585349) (lf 107215270019136) (lf 4630585349) (lf 4630585349)) (node (lf 483379) (lf 15838576691) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 999913472794427460) (lf 68725987057755) (lf 68725987057755)) (lf 2072701)) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 4094124059) (lf 8707502790911056789516) (lf 4094124059) (lf 4094124059)) (lf 59930162274341) (lf 3211529)) (node (node (lf 33537051025429) (lf 1080966176425066536) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778691653) (lf 8117306060842591354894) (lf 6778691653) (lf 6778691653)) (lf 15906726115) (lf 3162439)) (node (node (lf 8412526040113757855876) (lf 98415820701710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972615) (lf 10335322138) (lf 14966972615) (lf 14966972615)) (lf 2056439) (lf 94568201674776))) (node (node (node (lf 2617368583) (lf 878307492130979886) (lf 2617368583) (lf 2617368583)) (node (lf 103915996881045) (lf 6936615357632695353352) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 8707800060372300988486) (lf 1826911) (lf 1826911)) (lf 16980484285)) (node (node (lf 954862087250813074) (lf 1117019164512288870) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860085) (lf 7305649320498383061004) (lf 68723570860085) (lf 68723570860085)) (lf 61029942616135) (lf 3375385)) (node (node (lf 10551960982613777367054) (lf 131956697563236) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7047094343) (lf 114358739402766) (lf 7047094343) (lf 7047094343)) (lf 139104127590605) (lf 3277151)) (node (node (lf 57727112224777) (lf 10335739930) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 8781641055673546145818) (lf 14698586323) (lf 14698586323)) (lf 8389566549) (lf 95666840125468))) (node (node (node (lf 1155211) (lf 878307492936286266) (lf 1155211) (lf 1155211)) (node (lf 1515671) (lf 7674584199774221926408) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 129756331606096) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17114833145)) (node (node (lf 14429642887) (lf 98967589650460) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730668) (lf 8117459182130410602508) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 66527500755045) (lf 3195179)) (node (node (lf 1335331) (lf 891787497708085256) (lf 1335331) (lf 1335331)) (node (lf 1925325) (lf 8117261028144852451348) (lf 1925325) (lf 1925325)) (lf 140203907735787) (lf 3342701)) (node (node (lf 163834346455074) (lf 135803645329476) (lf 163834346455074) (lf 163834346455074)) (node (lf 134154714497172) (lf 8560226089090658467876) (lf 134154714497172) (lf 134154714497172)) (lf 1040503) (lf 126456924258332))))) (node (node (node (node (node (lf 548869) (lf 136352529055772) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 122052099473459) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 127554355527716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023655)) (node (node (lf 17985282052) (lf 1135014320964337722) (lf 17985282052) (lf 17985282052)) (node (lf 1564839) (lf 103363220307976) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 8781695128555888640080) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17114800321)) (node (node (lf 1261038683667218452) (lf 138550008840220) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8523358271) (lf 8117504218126684389388) (lf 8523358271) (lf 8523358271)) (lf 8121032805) (lf 3211569)) (node (node (lf 15235063971) (lf 936823497270362120) (lf 15235063971) (lf 15235063971)) (node (lf 1695883) (lf 103364025614356) (lf 1695883) (lf 1695883)) (lf 140203773452463) (lf 3342703))) (node (node (node (lf 1597575) (lf 1116999920575774750) (lf 1597575) (lf 1597575)) (node (lf 130853629116558) (lf 999913478498795600) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967087323) (lf 130854501072956) (lf 14967087323) (lf 14967087323)) (lf 8523833403)) (node (node (lf 1712269) (lf 131955624009812) (lf 1712269) (lf 1712269)) (node (lf 12953526453) (lf 122054918258696) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 1144050660901912768)) (node (node (lf 10404224882845128286226) (lf 1144037459110920220) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1441187619047702584) (lf 693632412504244238) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117020816129425576) (lf 3309885)) (node (node (lf 125905692598437) (lf 936847138179645452) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747535) (lf 130851816718356) (lf 7449747535) (lf 7449747535)) (lf 16175145169) (lf 3391869))) (node (node (node (lf 4630683653) (lf 123156846174304) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 15973376110) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 15570108484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14020088513050675216444)) (node (node (lf 46731190542357) (lf 131956429316192) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 81373255860236) (lf 138001528610971) (lf 138001528610971)) (lf 134706081112293) (lf 3260685)) (node (node (lf 33537050976269) (lf 954858790057574446) (lf 33537050976269) (lf 33537050976269)) (node (lf 5839052807) (lf 891790796243107854) (lf 5839052807) (lf 5839052807)) (lf 1941613) (lf 3342667)) (node (node (lf 6912598055) (lf 9530433550) (lf 6912598055) (lf 6912598055)) (node (lf 16040714383) (lf 8781541976481743814682) (lf 16040714383) (lf 16040714383)) (lf 2056371) (lf 954870333587488792))) (node (node (node (lf 13355786375) (lf 1116999921649516590) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 81372987424776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 129755660517446) (lf 53332690001951) (lf 53332690001951)) (lf 2089087)) (node (node (lf 2080579607) (lf 1135043458626453624) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810909) (lf 103363488743436) (lf 68723570810909) (lf 68723570810909)) (lf 131407277777095) (lf 3195163)) (node (node (lf 14966579351) (lf 1080980470479093806) (lf 14966579351) (lf 14966579351)) (node (lf 7046995977) (lf 120955809267726) (lf 7046995977) (lf 7046995977)) (lf 9298240007368016167084) (lf 3490145)) (node (node (lf 128104447402121) (lf 936847139790258212) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 103365099356196) (lf 1744981) (lf 1744981)) (lf 16712114405) (lf 107214866432028)))) (node (node (node (node (lf 286739) (lf 94568604327966) (lf 286739) (lf 286739)) (node (lf 129754989961356) (lf 13288128563) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951430) (lf 8781713118765142343716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13872496543863466164280)) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 9127362568) (lf 2023591) (lf 2023591)) (node (lf 193520556818512) (lf 130856648556636) (lf 193520556818512) (lf 193520556818512)) (lf 16980582641)) (node (node (lf 10268893333) (lf 864790088797028380) (lf 10268893333) (lf 10268893333)) (node (lf 12953575611) (lf 120955675049996) (lf 12953575611) (lf 12953575611)) (lf 132506789404901) (lf 3424565)) (node (node (lf 55528894308389) (lf 9127780360) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794187) (lf 936830091722784788) (lf 1794187) (lf 1794187)) (lf 9372026984762365821102) (lf 3424627))) (node (node (node (lf 1335443) (lf 1026927928699289640) (lf 1335443) (lf 1335443)) (node (lf 4362461225) (lf 14764925020) (lf 4362461225) (lf 4362461225)) (node (lf 14967070931) (lf 13288128580) (lf 14967070931) (lf 14967070931)) (lf 16980598971)) (node (node (lf 1812111379) (lf 1144030866671910996) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 8560289124092278980616) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 1080959578684112926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1581241) (lf 8559982882616152113166) (lf 1581241) (lf 1581241)) (lf 7449976939) (lf 3440961)) (node (node (lf 125905692565637) (lf 16577036300) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181903) (lf 8707601877799440515098) (lf 5302181903) (lf 5302181903)) (lf 1007699) (lf 3383707))) (node (node (node (lf 11074084997) (lf 136350985707640) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337380) (lf 1071984266676387944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053717709) (lf 1044957166320730180) (lf 139103053717709) (lf 139103053717709)) (lf 16980599005)) (node (node (lf 83418980732527781374738436) (lf 1144037463741677664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450842) (lf 7305604284502109274124) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1099008067021611234) (lf 3211535)) (node (node (lf 10478164998020038606868) (lf 864790096044884020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 963883583311200390) (lf 999877188910612494) (lf 963883583311200390) (lf 963883583311200390)) (lf 1639378441399517284) (lf 3342673)) (node (node (lf 15503581351) (lf 1071955127135223822) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 8781587012478017601562) (lf 184724396580942) (lf 184724396580942)) (lf 9224480056518695862450) (lf 131954482806808))) (node (node (node (lf 13356032135) (lf 878307492533633076) (lf 13356032135) (lf 13356032135)) (node (lf 466967) (lf 7305604282303086018568) (lf 466967) (lf 466967)) (node (lf 69825364418591) (lf 8781641079862801956934) (lf 69825364418591) (lf 69825364418591)) (lf 17114718431)) (node (node (lf 10268893331) (lf 963857187447488540) (lf 10268893331) (lf 10268893331)) (node (lf 103916399665325) (lf 936825693676273676) (lf 103916399665325) (lf 103916399665325)) (lf 127008828350631) (lf 3490079)) (node (node (lf 1302681) (lf 1080987070233313366) (lf 1302681) (lf 1302681)) (node (lf 745539) (lf 130851414065166) (lf 745539) (lf 745539)) (lf 9298240007367613317292) (lf 3359079)) (node (node (lf 128105521160329) (lf 1071955128611618852) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262509879364) (lf 1062939679261229092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980549845) (lf 116561319460892)))) (node (node (node (node (lf 1106053) (lf 864777999202385950) (lf 1106053) (lf 1106053)) (node (lf 909359) (lf 1044943977214443590) (lf 909359) (lf 909359)) (node (lf 9076798001593970114710) (lf 1071960072789721148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712016057)) (node (node (lf 1216014783430770703) (lf 1116999922857476160) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 8117459179931387346952) (lf 3825639449) (lf 3825639449)) (node (lf 15101321437) (lf 129757942218856) (lf 15101321437) (lf 15101321437)) (lf 16980385985)) (node (node (lf 12416393365) (lf 864793387331960860) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 130851279847436) (lf 12819325087) (lf 12819325087)) (lf 136904835915945) (lf 3424567)) (node (node (lf 10773348927599102173188) (lf 1062947927477813256) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15906513101) (lf 108861583835156) (lf 15906513101) (lf 15906513101)) (lf 16175194349) (lf 3408249))) (node (node (node (lf 1089541) (lf 95669055479854) (lf 1089541) (lf 1089541)) (node (lf 20401618984) (lf 16577708126) (lf 20401618984) (lf 20401618984)) (node (lf 16846119067) (lf 1071965570347876420) (lf 16846119067) (lf 16846119067)) (lf 16846250171)) (node (node (lf 14161191059) (lf 1035945575126450262) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 78074720927756) (lf 16711622809) (lf 16711622809)) (lf 59930430971941) (lf 3547567)) (node (node (lf 981886983751221386) (lf 8486285992607378423848) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630403) (lf 7305649321597894688782) (lf 1630403) (lf 1630403)) (lf 909419) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 1044912087350706188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027448519) (lf 8781496940485470027802) (lf 14027448519) (lf 14027448519)) (lf 2007267) (lf 83572212072472))) (node (node (node (lf 1105927) (lf 139651064365182) (lf 1105927) (lf 1105927)) (node (lf 103916265447573) (lf 76974940848136) (lf 103916265447573) (lf 103916265447573)) (node (lf 1135030266232520908) (lf 8117504250012521594950) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 16980549853)) (node (node (lf 117110136316053) (lf 1135032463510175844) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026781) (lf 8559982881516640485388) (lf 35738222026781) (lf 35738222026781)) (lf 1099008066820260004) (lf 3326223)) (node (node (lf 34636696870927) (lf 131954281644096) (lf 34636696870927) (lf 34636696870927)) (node (lf 5436399685) (lf 8117459183229922230286) (lf 5436399685) (lf 5436399685)) (lf 132507057823949) (lf 3195229)) (node (node (lf 3825541157) (lf 891797393312735258) (lf 3825541157) (lf 3825541157)) (node (lf 1080987069898670284) (lf 129752707727386) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8121131093) (lf 107212987154460))) (node (node (node (lf 9740061028098481635332) (lf 1116999922052169780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515699) (lf 8559982879317617229832) (lf 1515699) (lf 1515699)) (node (lf 140202699612375) (lf 120960238452816) (lf 140202699612375) (lf 140202699612375)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 954855485616750620) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971885) (lf 1071933684510654476) (lf 139100905971885) (lf 139100905971885)) (lf 9076843046387410583718) (lf 3309861)) (node (node (lf 1843353) (lf 806222407751811080) (lf 1843353) (lf 1843353)) (node (lf 1695949) (lf 693635711039127572) (lf 1695949) (lf 1695949)) (lf 13503584176538450182190) (lf 3195245)) (node (node (lf 1044936279962468488) (lf 114354578554931) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206549) (lf 8707755005684329529380) (lf 134705007206549) (lf 134705007206549)) (lf 16443416757) (lf 125353654517788)))) (node (node (node (node (lf 1597573) (lf 1008893187278503966) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 13960110160) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 120958896275516) (lf 6376087635) (lf 6376087635)) (lf 8389615723)) (node (node (lf 1171593) (lf 1008922874092453972) (lf 1171593) (lf 1171593)) (node (lf 8120705081) (lf 114358336749576) (lf 8120705081) (lf 8120705081)) (node (lf 15101305041) (lf 8781695135152958406748) (lf 15101305041) (lf 15101305041)) (lf 1144052860462170336)) (node (node (lf 1269787) (lf 1135012667535654940) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 6936642382528994508814) (lf 17114325151) (lf 17114325151)) (lf 136905372803241) (lf 3359035)) (node (node (lf 125905692565667) (lf 76970377764876) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472298815628) (lf 120956211920916) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16175194321) (lf 3539321))) (node (node (node (lf 1409392645) (lf 116559776407636) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 15839158380) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 1044949469739221060) (lf 68725987057749) (lf 68725987057749)) (lf 68727732019261)) (node (node (lf 7748434236364146507923) (lf 1144031966183538774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341787) (lf 8781289767206029213708) (lf 4228341787) (lf 4228341787)) (lf 107598678058756990325784612) (lf 3227913)) (node (node (lf 51129237069845) (lf 1080969474959999016) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 8707601871202370748430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846266603) (lf 3162443)) (node (node (lf 1368103) (lf 891811142040076302) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1071941381092048922) (lf 16040714439) (lf 16040714439)) (lf 2023635) (lf 783709907374686232))) (node (node (node (lf 4764852231) (lf 963865987097739310) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 639585918440816648) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332690034775) (lf 8781587036667273412678) (lf 53332690034775) (lf 53332690034775)) (lf 16980353213)) (node (node (lf 7822230218758660702340) (lf 1135033563021803622) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860061) (lf 7674584201973245181964) (lf 68723570860061) (lf 68723570860061)) (lf 108203214782563847118798886) (lf 3424537)) (node (node (lf 10671579287) (lf 1117019162968784998) (lf 10671579287) (lf 10671579287)) (node (lf 5436399625) (lf 8117504219226196017166) (lf 5436399625) (lf 5436399625)) (lf 139104127590573) (lf 3318163)) (node (node (lf 7046766601) (lf 16577151002) (lf 7046766601) (lf 7046766601)) (node (lf 14698602707) (lf 8707908122574102265882) (lf 14698602707) (lf 14698602707)) (lf 8389566517) (lf 107214061027356))) (node (node (node (lf 1171595) (lf 954870335869190202) (lf 1171595) (lf 1171595)) (node (lf 2023609) (lf 90169080578056) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 130855843250256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17114833137)) (node (node (lf 7895918115861830975622) (lf 102266124582940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135012671898681516) (lf 8191246158425383026700) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7047274597) (lf 3244331)) (node (node (lf 303139) (lf 891811141637423112) (lf 303139) (lf 303139)) (node (lf 1679499) (lf 738671707312914452) (lf 1679499) (lf 1679499)) (lf 140203907735783) (lf 3162479)) (node (node (lf 163834346553390) (lf 557107) (lf 163834346553390) (lf 163834346553390)) (node (lf 1098999269653364884) (lf 8707800041680603316260) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 974951) (lf 16107266076))))))
set_option maxRecDepth 524288 in
private def p22470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aae355801499970ebc66544f78c0e13da682c6071a3933fe1f08d309273020468242a3854624e267dc60319f504d60408134826302040984137810204da09cc08102710d5619b8354869b0cdc1a64ca980fe32a204dc07f01350b4612282d0859f0914167467b8c0a19ea099c08102650f9619c83e4811b01f404646198c06186205fc249017d099e121826689f3181c27c44f38c0e13ca27ac60709e90d4e19b8352869f0cdc1a744ad867612b2652c6091949103e304840e882f182420b44118c12104220ac609082917062e08d508f5f0c143d747838a3a33fa3aec7830eb9349609d80af1a4a022a6d5c3bf0725368e2158da29b530ddc1c184528f0b1d7c3c2406380c601941484da78a5e15ea6d2c643089106f60f58290836b06f400e81b49b4710a42e74d799af216226d0c1ef05211c763b582750e6a1c72373c7a30dcd367e2958529095213e26cec6130d51366e35e86c38f461b0a6ccc1a703e9365e19c83929b2b109c2294d938c861532676cced0469364633882230b1d0b3612282cc9b1f173c6bc833b07251c2e394870a9b1b0d84584478d8f1a16c26c5c051016a0382377c7690ddd36263ab874a9ad31a946b4858e9b0f0f9c22c4d859972022a690c6091a41360e21384569b0316741eb46d98f261b62165c245059535fe2d383d69afb0adc1484d7b872635e62a185410b9d34b62138d2c9a9f0cac14886170d51170e24e8d4e8b6f16dc2e186649aef167c6bac66f0b1d35ce10789049ae318bc1654d6f8676173a6b6c2150469065e12581969ac70db46b14d6b99d61dd2694c36b1a5135a6109832304691c963c187248d971ca43654d67828202226b2c70704691bee37d87a10e091d5e3d18756882718242094d63857a07fa6b0c42709053576213866f1ab9357e2138d5d892a120a6adc3a916a9356604080b51a09355601c8d549aaf00e40434d5586da35126a9c6090c0a11f26a8c2830b9613d230ac6150b9d1ba63c186e89a9f19bc2414d4d8ca219642e74d4b896e2fb26a4c1db19e5351e1be83770b36139c2c44d459a7a021a6a1c643029a153465c808886570cac19782909a830de41bf8d3f8492091c01a4d3d9972153269ac0391a6934ee0e982369a731aa42c286a29a6f00e41098d3583be33c2384c75f0e1134ce014801b073a02323bdc1e70521160e0f7811900f512163af877a890312141c184808afb160c2be83929a6303dc2084d2f84fa09e40b64d2d892e115a3a3c74706e933e636587290e9d1afe3c986be90531b3c3bbc7a30eed00b6016802b003200841c380f319f10b0611e81210581205611e82c08f5f0c0418388150e2620a23d6c7af0f5934ae2108159025134a605781289a4f1b3c39bc7a30e6d34960948d238dca1b02690c0fb07b6104a39dc6cb0e521cea399c7330e6a1eaa387c79b0e1d1c7e3d7871e9a3f0c6c1124d1d8a2a13da68dc08105e2340a27bc1cb09ed346626085ce863b2e24128422d863a16140e4822c9a2b0c742c64d0f80fa343a3aacd190ea92b562f882689163052c56a4713863222c235bc6b70e25094611d82508ea31ea43a841099a2a042268cc7af0f2922c604082450c6a0b423ccc72f0f361e6240fc0eb01ce22c43c4881e9a2f042c68ac6b50f3909ae121826a9a27161411342c9810209141644d1184860a9c1334d0f8ab6083a686c55903712e2638687968f130c7c3c44b7596ea050c5c4478b8d6e1cca36fc79b0dbd0b2618782c88f13020403f80fb1a191dce3c487728d731ae43c585b0999f1cb4386c7a90e191c5635c871504e91dbe3d7876e92ff09d466786dc8b8f171c14846e186ae25fa35ac6b50dc1343623d816c995709146554d0b848a181431a85ce84cb090c1324269848609a2655c635195508a629a854c844f089c143822881df03bc08e4d0981e604720e8c18503a11b6e3c186da9a0f0f6c1fe4d05885a04ca131c24304c5340e122862f059d24e614f82991271340630480f307b6104267fc6030bce33ea67ac24505911de6301877889b3180c67a44d389a616dc26c4779856a17a430c4739856607da2dcc77908031e4c39c4351866e0d421fdc3fb0b7210022e2c5b50b8a0fe267ec24901ea32b20fcc2b3049203bc65641f583ea09ec0fc4cfb856a186267cc0f101de11fc1c7803499ef035c1fe4cf5856e1862679c04119e3021c677c23319db1b0c3d1870699d71e8437d4ce9896a152a3acc6c70e031e0c3ac46b38d661c02673c53b0725339608a80d88d631ac439c46f78ebe1bda671c42f0b9d338604a8cbb03f91bf63d186fc99bf086c04a4cdd812a32ee65d86fc99b710cc1c94cb7808232dc04346ad8d821ab437d8cd98a6e085c0fe4cd78092076c25c819299ab0ad40f846b18d621b14043473d8f421cf2669c6f30f461af2668c5350a95333e3d78714999b1bec3d086c09997017c04a4cc98d9e0252663c095198b0db40fe4cc3812a330636086cd8f421b3265fc11305211b963d086e4997b1b9c65dc7a30d9d32e63bd875f0d9132de0c986c50deb1e4c37a4cb5896e152a659c26f04e60c9a658c7310ecf1da43b3440787b2101a657c3c30b2132b630381cb052132ae18c82d099530f1c04d41ab833a06ac01a4ca78c0a161c0e784f8994b03cc20841a5894e137a0ccc199034a00d2305c5fb0c15257e2fd85ff12bd) (q (ReplayFast.packedGroup 6 0x1adc3d54ed1871a0e0c767c6070c0a1622766c35d06b230e2765c06d06a13b2602a80d89d8f02cc06c407187120e3c14280711a7d39861ae8369152934ae7068cbd1a5525c602a80dd01b6090c730494386c60d7461749419282250c28589709283143428389409d8b018c03d4ec38776167c1eb4ec18a5e0e9c38c4ebf865a05ea056c10101593af60a48db31d771d64223445b88360e9439f445588aa0dec22d4d3d9a7a022a75cc43302ca11fa75bc2bd0e8e1c0c0ff4cf999f20f3a75ac11904ae0362759c6c90daa021c00080929d6314d41004eaf82863ab602180848adf175430545678ace0df42b74eab86ae0d6c54f46e38dc61daa754c43302693a9e073810a8c5718ac3168392834b13f40d24ea5842e07fa751c0670f1d39f61cd8452861f010425b8e7c859b0c3c1664ea1860e0c9a74fc305064d3a762d985bf07f93a6e1828799853e17ec3cc83269d3314ec2b54e978b463a561cb83d69cc705642108e6301253a4e21383c307253a460208086995f19bc657467b863e19ea747c45308b6106431e87190eea153218bc3171aed3a361c685689d1710b42294e89871a114a377c4951bad14e62198d7689bf10b409b415b84ea1c5c377877302b6137c20e85390e31375e1e18dd69d0f1bf436185350e7e02240438125000a0802742c1651aed3a0e30185229c0710cc7014e81802a1b1273fc65b0946115c1c685648e9f1b5c3a7419382fe064a73ec54b1cf732e40434e79883a1cfa73bc03f010d39d611980971ce71b343824e718016393a6bdc3371af539be27582909cdb0ef41a84e6b8d9a3962734c02300f5399e02c87a9042a1acc36a80909ccb14ec2c74e638dae1d1a72bc5f51cad398605982909b23364438d4e5d8a5e39747214e5f8a6a152c72ec4850e35396e02484bd067d396602f83af0125395e0d682649cab14d439f4e538cde16226bdc3bf1af5394610d80969c9f14d40fe4e23826e388c0994cdf876a337a726c2990c1d392e22b84530bde18ac2e745b18ece16c218bc317026d337666e8dba9c931d7c3224e478eee3902722cdbb1976332a721c4bd1c8314bc2a54da183ce368271fc53519d138f61d887189c770aac1334e39867a224271bc22104460a4229fc3f50a7d38d61f084129c6702d409b4e31872604dc31b82ca9c5f068401a4e2d8a6e07f2056c0ad019d009601281b8999b14d41008ccd011138ae65d80969c53102c1f24e19866e3862713c1110521389603782909a5334a40494de99bd2024a66dc53b0102336a711c3170e811e3e1df878e9c4308540bf8cc69c3f05fc0c880c30029387627385249c370e7410380530119386629d8daa9c2f1cec6d74e15810a1b6e36d86c69c27086c7064e11927204dc22b81630e81383e15781f29c1b0ecc0ac80969c17020405a80d9033600d2704c0d90bee036a703c4a308ad14fe29f853d0b9d381606c80db0bee0992701c16502653806057813b1a5536ee29b817f1b75065e1f3833d032e03726ffc5371aae1b2c3a34d979b46173c29f83929ae301fc1e385950a7613246cb40e38a760efc2ca8d7081bb038c00d80dc9b2f34c46cb4dfd82c2026a6fdc4350b9d366e6cd80869b2f0e642b286610ca6368c6cb85ce9bf31b043668de29bef0fb40674df58caa173a6f9c3991be3196c2b241c58d921b0435986cd038937be6f186cf0d8602226f6c3df08ee10426f5c6c1011537a6660808a9bcf1aa435386290cf5379618c86350cf534662638d189bc708546654cc5998a34926f0c7730e2d377e1ed84109b830ed46e04cbf8a7616542b4411b823632fa6eec6cb0109376e3378d469bb3166c2e1866f1b7d375e337847c81f303d407c80349bab1ba436980929ba717cc26b4dd18a92112a6e7c17f03f93736273834c99b70f0c66d4dcb80ce00d26e4c38d0b85332610a8cc91b8f1bf429a82150e7e004c0fe4dc5842a33743d44dc383fa1c0c3a34dc180b2337a6dfc38d0b1136f60a180889a63061c6984dbb843e07f2201c6c101110d262c9848109b6100c1a44db988361d1a6dbc3c100d6084c04d4db5830a00d2095c41d025536ce0a4803f011536c621985c29b5f0fb419f4dad8cde1a926c8c7850af135de05a81329ae3139c2c64d5d80b2024a08bc10f022e0a426a8c3bf069d34c626184e30959349602c80949a3b0f04035809a99ef02d406d4cc3810e000404a47a98a6a1e9e10a81fe8f4707b403d47a18c6a0c64165479b8436332a3c9c1591a56002404947918a5e086c2bd478f89ce0d423c6c0591985071604a800b03f907060e281c104651dfe01f8d248ed30f1c6c84583809a160a306c3c31aed170e1e185c28c0317dc67b41a58bfe0692270c5ff09c1137e2ff84de867f0ccc19f44078c02101a2fdc5fb0c1918462fd86108c1f17ec30746698bfa19a21a4c3350691093e11d824e84a708ec1294741848a35c239ac3c31ab91bc639a86f08dc71cd437147298f361d02357c79b0d5d1c0e39487028daf1ca436b473f8f461cfa379c7a30de51d4e3b487528ddb1da4376476d8f521e323afc7a90f4d1d163d4876c8e4f1d7c39340158f26005238cc7a10e311aae3d086aa8e871e843bf45b18f2216c23a0c78f0b610dd63a183748e7f1d041ba471b8e8a0dd238cc73f06e909d638d82748e2f1c6413a46af8e2e09d200ac6af0029) (ReplayFast.packedGroup 6 0x270c125838702820af408e8b6d1ace33343608005001e060c3728725025a049c31f86430c821084211815316ce2da439484951abe1d94389848d1101047603f8081165a092c08e863d0e4a010c5a5411d823a0e441bf87f30ad9047608e802d003200840d4807a8fe701fc0408b2d057a05041c8837f035a159404486c90d663a942cb8b6e823b01fc0408b2d07220dfc03e8a61007202ac3f988cb0c7a04745a28141057a022c36486b31d4a2dbc2cc856b035a159208ec2050239232e3f9807f14c200e40408b2d04961c945a2825d040a2c8c09d87da823b0e441bf85a502391c960a082bd01160bac39286c68fe701fc530803916da021c29a86c9090a153403f8a610072021c36286d900fa02ac0408b2d0496232c591813b015e03443f983d50ffd1fce1f3863d071e0dfc03f845116ce10fc3f948cb80fe09745a2863d071e0dfc03f86431c0e2d9a455c03f00822c8c12e8b3a913f039c058886186d6024a176c07d0346082a164c2ed0591217e45588cb088a227a08ec65d0ad500b608e807d00fe00b408a80aa823b00b408a80d702020e3c1bf807d00fe05dc229811d10c22adc42f8b668d7f1afc03b4861820200b408a838f01ae0dfc0bb8453023a092c03e821510c2295c587805919960974570817f03b200ec0c88cd300ed332e040807d15ce0af40a287e50fba0c5467a4861820200b408a838f01ae0dfc0bb8453023a0e1c42f8aa5007201646cd807703be35fc645485f82861fcc3ed88ab05ee343c3ff411d810201f4010807f165a2b4c539803900b2085404386c10d8a1b3435f8ccb19be01dc5e18bd903be1e3c5ea402d8556020403f8f5f1a562cb40b780a902ee342408e802d05120a345e98215044a217c409846710c134ae6958101049601fc70a8f5f05563d841448f689ec33d7c1558f611ed13dc609d8143173d3d866958f5f00fe0a341128f6f01e204ec0a18b9f042a3d8440981591741385670a8b229edf08543ee4f61892600b2695cf6100fa02045698ac71ebe0e3c1bf8d2b027e2c3c2508f629ed302a408e4d2b80fa02046954f6180fa02045698ac705563da27afc2ab010201f47b08ac715a63d7c7b4c26715ce16d415e813d059e1f927afc07d01023d845698ac7071e0dfc7af813f161e3da40bb84569ed301f47b08ac701022b4c7af813f0cbe2c3a7afc07d01023d84695cad3158e02bc12581011ebe08546958f6916213db617b87da9ed30e3c03f87dd02de170c1134f61849604047af80811ec22dec5e4803f07523da404286c10d8a1b3436c80cd00123ca27b5c6630ad53da60408149028e2f445d98177071e0dfc7b1c65f08ad3d8612581011ebe38545ce83a91ec23d8c7b3c6c90d821acc36682151ecb3ca404b800b024207ea7b1c08700862e427b0c089049604047af8e150d821e4c5d086cd0d921acc5ce83a9071e085479480970016054c66c85c3174d3d7e040807d00fe2c8c55b8b2d1c2b00fc057813b1c2a03327aec13f15a522ae7ae8441088622aa7aec7ed087e20227adc33706723c0a7acc5e909b13d5e0e7822a88e319cc0b5848286e30dc42384f558912120a7a9c233053608d27a8c14d01113d3e0bf8cd89e9b079427581d09e97076411940b18162039c0944efd87663bf27a4c2151e8f3ca473982329e87014c7a14f45842a08ca7a1c20301193a9629b8ea485670acc0f84f418c9e173a79fc1d319e53cf629b817f0af21c0c0fe4cef99de02526c4cd89089135de05a8d77086a24e479dce0907f2036a677c6d50f0a15ea381c7030f0d1d861db86eb80ce0d421b8c7610dae024a1b7c21b19de0222008c36f00220dc479b82bd0dd63ce635982009e6f0af40a2812c9e6b02e40af81329e6701ac3c74f31865a0bfa797c1e3030a06ca796c14302513cae3ac80889e53085404a4f27899a13142e74f2599f236ca791c48b074a0f3a746c37b1d193c86321852f1a793c7e0e18f1d894e138278dc3c700d613b41a84f19874e0f3a3d8c7b10cd1081e264839d040e32fa78bc2151a693c561ed80fb08213aee26485669bbb11246ee875a880f10cc20480bd07c909be32e8566821b3aec04440ed81da101a082c10d04de0412712c2990bf501b60368e249e271e4c3604f119b82326a787c1410f253c36283860e9e170b2c09b4f0998fa3c146244dab866e36aa783c06b07820d3a6e6c3bf1b993c161b28aaa9e0703cc2094d6d8e1235b2012c0170049094e5c482529e0300bc0dc4eff843608ca77ec1591ab939b60a38084929f309425e8c12929b104c7368410920325344a788fd05aa24024a7c94d05ae0b6c4a746e9815e00fc374812c92a7139c2c6822500d610441aa494d91fe253417089529ddf09141218eee9df7319c624835718f9367632b8d9c9df33be462a8365185d3be61ad835f18713bde6248c6706b62aaa770c0d71dc13bd602180869de70ea404a4a0994120d8c1b4897a9413264c1b28a089db326ec02c89789cc3398476c8a8c9de3197c22a4eef865a197c17d4eed897a12dc57a47938dca1b341d987929dd7165c74c4ee98982368a773c0f700693b961c683830b36138c2c64ee389da0d52374c6e90d8e022a2c9c6070c0a164a770c5f704d13b7e32b85f308a93b7602c80909db70ea404b4ed986ce0d846164ed7871a0dec76ac5970ac939362ec8e4c9da7))) (q (ReplayFast.packedGroup 6 0x51415e8b0f1a3620e403e865b041d00b668d807d010202c4569802d15ce0bdc3de8847107620e414e812106020c9c407865f0e5e1cac58786df0f5a04fc2208107107e039407588430f120f6c42a841108ba03a2136c26d053701f404080b115a601fc55b802d05360afc251849d161e2c4409f8159059205cc3dc42c980fa01fc0588ab701022b4c24e8b1102b2128c587841d091226a44d681730766205c3d7829d064e1cbc36f863f020e03ac1b842bf80fa02c40408ad305360cb4573429b828a128c587426d80fa02c40408ad3071e0dfc22b8b0f028a2b9c42f85f7027e2b1c12e826d00fe2adc016832d0d4a05ec10a8153063e199c03e80b101022b4c09f8ac7028a2b9c12e8ae1083a01fc55b82a1162e19bc588816d0766383414686d30eba11cc221822510d109b6058807d15c201fc55b802d04da0cb40bd815305362c5c150c3b51c5636ea14dc07d0b2e166c10683911a7220da136c07d00fe02c410a8ab6845b0ed4677415b8e9e383208ec043010e1cec72d40b181620e3c1bf811d0946115c32f865b02b508760a0814716f5056e1c7837f08ae18f4040821d02822f5c0ad8bbc843b3094609815b808604a604386c9090a08a2091c5d30f310476058811d024604a40a081431ee2307c644825d0766300c0208f67010d04a6091812901620474016824b0102276c5e88bd3029205341d98b7b17660cb412e8eb3175a1bdc020817f0322021c14d86c10d9a024c04b805900b60874117815b0f89048e058811d005a0e3c0408019005212740918bd1029205345bd8bb31c12036c12e8bad0082021c36486b31b762f646eb81bf87b60fe2091c387093a0e3c238845d016204740168243027605040a18f71183e28c45168a2f065a095c12e817b1806059c020817f052208b415082ef037e1f143da888d10f6123409187650dbe041402c8e81010d06fe0df826d091a22043e482bf053a0b24397872b0d5e1eb440f80e9119909b63b2876b0dbe1e2c65982c904da0c0408387c285930c9c14e81d7042a1efc0e487ba85430204423883b05fa123438982d10ec6215430d87ad060e19a2116cd1b05ee211c3de883b1072123414e830119620c9a094c0b1023a00b40a981290282050c0ac822d1912307c24e8ebe845b0e3c1bf8387094605ec22b832d0d06357c61041298102054c058811d005a0e3c1c3807f042a04a45e9849d0b8605ec241822705920cb4341885b17660b7c4344129810202c40a9802d071e0dfc03e8129176605345e884a302f6115c32d8683041e2154234884682530204058802d049601f400c802100fe0cb40bd84a5094602ac5e8814916f609745d6804102fe021c36486f70322074c03d410b883a3cb4691808881d3189c33440b18fb602c4094811d0fb20aa40d181f103923dba058c0b1023a00b400c802100fe01cc03d87db05da0b4c17987e90f6e1f5414e80e702161ad43988ea1042a20343ee822d0ffd02c609480e90fb20a841b580730fb600b43db829d05da0b4c7b682ef10121f9431183270e5e1cac36f871f020a205401f80b086d704a43ec817300fa0e1c03f87db034608340fa8e9701550a861808307101a1c4c3f2429b85420a6c3e24129823a08540e981290ffe01fc2cf82270fb904a600c8021005a01f403f807b015503a60b887e8816302c40c0811d0162022c36086cd0dca002c007812902ae0dac14e80e902a61e4c11f838f1e520ed439286af0e5e1b72392c72514691ca62f5839086d7022c36086cd0dca002c007812d06d63ca2392c5c314911b7615e83268253218409440b181621f6a31fc05b00ba1aba074c6e50d9a03a20fec21503071b0436686c90d6633120adc9dd14e6042c05486dd17921c541d4805d1e5102c6016811d011602c417982ed0c7d02c60ad818301161b0437286cd0d921acc08e802d01021edc3f4829d0e4a0bbc10287e5175a27ac4f482bf042a07f41b683731e52349405887288e4b0bb4016811d011618fe392863e8e53042c02e897e8e4b1b0436686c90d660064010821503f607f415e836d1a4a01ec543463f8d821b3436486b301020064010821503fa0db4692807b14e5056e03e815b041d1606156826687230ab430c40e981d2227a0adc08b023a00b4125807d00fe3db417982ef0f6e1fa414e820d034606b412e87d902b6089c11787dc82b71fa43fb87ff0fca0c0411e86c90d661b14360815b045e1b243598e4e82b715c43d986d90d9a0e3c1bf808117ae29045d28793042a02bc06881fd0fba00541f3836d0b02016c02e8459012e1fec646850102b5060e04586c90dee092c03e818b032a12bc0c18f6d0fb6083408e807f072216d61138f6e87230e441bf8ed48307022c36486f7049606542578191031604741c8837f0102060c320884f0a1218fc39287290b6a17c4167856d10720af44a74729895e062c1bf808104ca09e467a8839057a253c6118cbf184d1c9608e808b0d921acc6dd463f8d921acc6dd863e8c830ab42f582648c7f02045ec84af06fe213c2848bd5197e2f5c25e8bbc8307062c03e820a823b01fc08e8b3b008205fc016824b0032008404386c90dee06440e9807b03b2298208ec07f01022cb408e8b4504ba2c8c09d824b015e22ac04586c50db203441f3818316ce0fb45a541839eda0e3c1bf8458823b01fc4e38081165a) (q (ReplayFast.packedGroup 6 0x27ae0a68f208bff17fc2f6852a8bff14ac29484a909ad02c615e8141016237aa048c21302a602422fec5fd0bfe15d2423c25d13d515de1ca849f1afd153670a841088e7015c1a84219843231f404f8219108e36c404f821906662a7c63f8d570a5e1b243608367090a1c243c28c7b0a9a2a4c03583c106a20d3c2bb8c790f76213c2398bc91b5e31da2bbc4db0c7a38b410982350aee0c8c333849d0d4a2fce28986a2953b2ff47518bf29303021c25e8cb10d9108664c084fb1b62010c199836506ae2a746628d37013e2ab410c8aa7074e01ac1e0835109b6107a69bc043010e1b0c3608333078a027c0b48aad043234741d38ec1042610645c44cc5813e3c2254ec4fb013e385a537c2bd016126061b28363013e2aa2494cd371a3921a664b84b918111db62978ce88a1310b444044bb810e32e471f44b1998a1b22211c5091251107e29780870d921b0436187851d821d2c2ba8461079d086602180870d861d2c3648785090a1b044c0897d066621a454e83cf0a5e3b0472084890a9a188425d84b1087a2a5c2118a9908c2107c6d385750eda08643b88f1c88471064297898112fa0f140b48b890906084c10c86671c5a15d40118f1d1b5e1dc453784230ed938961d38e249cc70b6411a4e5d8a2a16a2423ca9300d61e3c4234db1813a36c2427c3b1109d36c66d88b049c7b02dc1fc46158b9e132c30a4e2f857a3a92716c3c502d2026a2c2c5850b0e148a6d8c09d1b6138ae2978d909c4b14bc2bc4e1795523ccc54a4e1587b6036a223c41d07da04fc2234e0b84b603726fdc6430aa1376610b853702fe370a6d8c3651b61185614881bd0c2a148a6dac643028a11226d8c09f14ad36be0b089389b3717d413342ef85de099c2f884549b2f18f422a4d8787b6329406c476b8be60fe2378c6f10ed536060178ec89adf14bc1d6873e9ac739543a546378c6e0b3a69fc4f106a933361d28ccc9a63190c695c52f0a99349633a863a9997096c0dc41198232332a691c41d1d81346e3ba80051a2b33ac7274d0f897a234a67fc243048e06e267bc4dd138d33be02681110166036a669c1e903c60a42666c52f109d332e12d8ec8998f14d46e74cc58f0a271a661c5831cde0d424e3c537138d32fe01781b29967088c68e488d87822232658c48519a1316e506835914512a4e77c8eab152530ae10b857a946314d45184bdd866639720dec1e503792e26297874b0f023c645c4857a817302e409c4bb786ae2bea5c4c6671ea928c651889dc83a313a40e8485f842e217a518cd6b1b9d27ae05a8ec893d310b409a485f90be35ac72149dd897a152a4e3c2170af1270e1ab8c64935b26b41ac8367152526b662d835b154525fe423894f86ca23361b18aa891970d8c58948ab885a38ca030c07f00c2013c69f41b1836238ba44fc37b071a15aa446c6070c1201ac1aa488182c204d243dc87b028205345ee487b976e050c61547b38086050415e87b3011521a61d383a315392186303835490bf05fc71648558732365a427c4210e31211e63d8367153d210e20d85371c7903d61248245026d03c607a80f11d9120fe2f983fc907710dc6fd48398d86207a2b6c37b071a15b240fc74b1e45205e67c80849027007c01981b2901f17d4132480d8c0e3a0a404c3990cc634b23fdc25d03691e9607b87a48fef0ecc73147f38752330a150c21f0541042e0a1810a8dd304ec37447e9873239fa3f2c5d31d351f761e18dd8870f0a641c347db883a3cda238c49d08e1004600980108bab175478647d9809a3ad2038c28300e1011e0238dae857f0a6415f430b809e3cba074c30b01d114062808f1e8fab0efc77147c989463bc23e2c1651b611f0e1cd8f428f7f0aac77047bd8a8234c23ddc60919fd1ee602186ff0802361c19f42018a6e08023dac3991ed51ece36485371e711ebe21684568f4b03cc2058f3a8f33013405a811500f603641548e0b03e50906026811519ed08fe120823f00863a0475647899a2a16223b1c241047600fc0a480d08ebb109c24b84528e9f010c70b8db285d7127c1eb423d847a08ec0a6864305d51cee20d8ebc8e671d6c3658db28e4b086c6794723877a0e4a389c7490d9a1d2c37e82150dbf39c479446dd99ae1bd437f46b98d721e9432346d3867235ba35ec3bb1b011aee2198e848d5f0e6c74546698766024a313c051011916d635d86cd0d7a1bf47104591842a331a2c5c3db081d11ce20d8e3c872316441c2858a870f0afc5c48e4c86e30e74046436b816a04c217ac33700de36d2179c6230c8d0bbe2fb80d71c750bb607d816c85d3177c12842c9853e174c16c8623064e1ccc32242bf8bb2093a14dc5f104c909b62ec8e2483ff0c54168412d862a163a094c02d071e0dfc040807d003200a458b8bd9025a04ec0a08143174e309c64780d91896010c0bb84570c7a198c0948c9a825b01fc2da8b6e820f056440940b199d61b940ff81fb06e6003c096402d805a1f6c03e80b100fe2adc0408ad3020e20241368ae705e61fa417787e50602048c40282ad0bd6186410a87dd044e166c3ff426d81020b4c15e87e519ea0c547b74107805a01f404080b115a6346c7b687e5057a2b9a016c07d010202c4569807f156e092c136863d005a0c8c17a8ae7057a0ba439186cd19d608546b18f64805b0a6c136807d010202c4569802d05a6) (ReplayFast.packedGroup 6 0x34a160c309058123be5618ca88f5b11746d388ee81d31eb40744d3f885a11425c5c39d0ac92dd60058dc29593122c3894ac386ee0dec2414ac180de0efc69f4a9195ae2bac0a28b18836f06140db48b191622a445ba814917152a464588ac2924f05040a68bda81db11bc076492583ca25fc61f49238c06181434f48f5899214aa478c9ad11e230d41af8c3e89eb0bd427a48b191ea22c45608145159122c609e88b091eb051c5ba4445888a110c45048f1935a2a42477c8ef11e2248c237892691e311a4233892491df23c4477846511e93ece2978d429f63106c2458faa9f4704547d14dbd8a860e4a389c3a90e260f3a691cdbd1a463ebe54383651825348e60986c10666348c6138ea31f5b0d5c60c40ef843e08b206ac0d501dd210e19988429f570fb475e4fa98b323a526c2c0431b0a1db2673c07f078e339a7d3c6730636120a744c37d1d113dde2ec8e4d1c9339243cb4d4b9a96311a77ec2b10c31064e01d81928a2f145c27b4e019cf6311a1a5c7bb006a0d2c07e841483e30a1c13c81f084633ca411886cf0de61bf40c882d503f532f67008cbd1df93dae2498ca987720f5a325c5ef1a0d192625e8f768447088c6544627873a082431345ab8c9216ac3254eeb84860aa41484e4b85d602aa18ec5d9063a393270ec06700f5375e6eb8e0783b2077c6034dd79512076c53c48cd8732381a3edc2dd0fb507967b588cc80d307940344a9b8b3a38724d6ca9b13590b2618082c88f230ed43c844c5892e375a0c3c4c5030d0c5e05a83169c6b0e747754e318bd206fa07bc0f71c6928ae7bc8a2a92a70efc4a9434987860d220cbc0811c6101260248196996f0e3472546bf83b200e47488cb70d8a002c35f44818f4212026ebc4271cf936fe3378dd7078636fa661c0671985164600080050b212ec635d8bb090ab38ec03d453d898221520c3c18709da14f27d2c78904493b0e2528ec29a770c8c69d4e51876a3942574c4dd0a5e0eb42bc4ad58b662ba466948699bd621a2194c2850b9a104218ac27906520c5456a4fa3809a35da118c21504623ca2162c4370589381e32d8e069f43019c25483509f3f0aec75246df842a1b7a7cec21901551c8e2198081066e1c8a7cdc6cd19bd3e660218333083a1c643608f929e17059449c4dad893a36b2775c209108f197477545bf89323b0a0a7c251029e1bb4388406387f602d408c80810b662ba42e2804f00c616fc06b81110522334c0c281b9006a17cc36945bf87f602d42e28e09108e0fe41ee8f0a8b6716cc2df4ae98b9a16ec1fc4acb80aa09740dd4ac395d22b0c09f8aca8a7b14f42564f978a421e2415a806c9a43109c6eb8d210e693e561cc865b1dd53e4e0a180849f230f8407b80be8cd301643344e878d86021c0038e869f1f01ac1e083509ef33de45004f8d8b761734121824907f203827c5c00519b133960268ce4827310cc122824902713e261e18d749f0705a468e4f799f063de27c3c1d919e53e0e04f8f8306c63e1c4e28cb1148d3e1e51c8ea31ec13e1629d83991d253e0e05189aa8273059409c4f8182fe076437dccd9042e1bec119473b89161cea7bfc7970bf539ce10b8f7e846339cc1184f7f842a273a7bec0591e5128c610a8a309ef70dcc225404b80fa012a0cac17f008a0652025c04b123d3d867b08a009cd739ac36046e186ca1b827bcc3651319372e1cc8e18923f091c12483371b95245e48f82dd122d1f6e2ef82f286e308241b840f5885a03d23d9c04301161ecc360800f0dca1f6a42ac4c710a93dde7488cb9997239027b5c3651ed523364668a8e9eeb003476042c5816a0b1409b4f739a9a3dc635486a50c2e19cc1484f6f8c7a35127b6c5f50b9d3dae1b48c469dd3131c77442ef86ae0d7c54742ab85560bba2e3c3990b8d080615e82009ed300147274509857614227b3c13b1791369e0798414840305fc1004195849a06525bfcb7f158a011456d4b7f808200fc5bf4c73809e2b825dac35706c631ca580c3631601270e6d3836313852ea620c8d90971704ec5da4b7d971605245d44a5394a2294c1484b7596ea05040a68b7c88bf117c6c845c78cc61eba2dec5bd0b8d3d9667c808693a31d3c4e84f6186ae28427afc3f5016e036a7aac3ed19190b0e0b182c313d130a605e83fc9753051c6144b8b971605345d44f3982861e4a79bcdc119293cbe0268cef01c209241484cb18a6e32c26cac4931b293cb605a80d88b7f16fc1fc4f21896a31ea189c3130b1d3c7e30386030a5132c60218cb083bb090c12381b283a304dc05e85ce832707740c9406980d20742093c2bd1d62003c0934a9b86c60d5c1b28a9a98b7316c1b18357142d3c361ab8b96979705340a08bca9de328341ad89849dc72a9c1ad8c629dc30d5c6344ed598f20d5c6314eb598fe0d945564e9b9d563a1677c8a949d0731e4740c365154d39fe645835918c139ee73d8e7f06b22a5273fcaa91cf70d9c1ad8c649ce334dc2a84ad585fa2b5417c4e6f87661c621a9c06706a526564ca8993052138b6036840d06a9385e250839508ad385630283909bd712f425a8c069b632cac09d8b20803b00bc00e80e09387270c6d3cc7b06b231526bfc6030c0a1a9a69bc0431cf5331663b83ed173932c61da821f038b07140434bfd907604e2549cb5d06ae2d5236fc0870d921b0435986cd0dbd)))) (q (q (ReplayFast.packedGroup 6 0x14d4002800119c123f616e88fc82b7056c79149db8cba09741028f3093370ea47b24385933604ec1c28a72937b128c7b14999919a16844cc4385937a3d9c4de813b007e0e144ef821913b627bc1b18fb5165d27be09d838513be26f410c89db06c62f7a4edcbd7007e021c1ab86c90d821214384878513b62cb45e18ea317b2278630e8d2a93bf04ec5de49cf8afe1a8a4e6c32d1b59266677487e8870b051c09d8999070a2ef24e5c5951d310e161c287b586c62f521c2cbb3007e272c4048f7917a62f641ab83a517860cdc1c285a10f690e161c286eb0f73136c25847b593be198c1cc87b50aca0814257838f175a1ee47a749cb9d460d5c5e149bf8d9a14bc38c800d19bd26f609d899b015229ca4cdc13b137a266c0508b2c9337266c7b349bd933604ec5e4813b007e26641ca84a100b22ef404383670d822f543668cdf0d7a2f624ddc3951c9526e60ec821519e526d62d183b71d2926961d980949343021c6608cde933b33e474846bf82021afa4cdc13b06ca2ef24ccc13b02922f424cbcb9f02862dea4cac65d0b42159a4bdc0cb04a11f6e21f87da8aa7154c2ae8392871f10a41c783830a790c7614c831c92f3193432a86d292ef343411949758be2099a4a6c28704f207da4a4c7410f421a8a49bc303024524d616882fa8f63087c722478d89163c923bec2151a9111de1ef847708710f4e1dc83d307251dc604c8d128edb01bc27883508ec3085c79e4755887a34aa258c4b1010d1d4e29a8d928e873e2c04347118c863772385c3c30b2e35d235bc44307e30b9c06583f081db175c07687550bf518962ef82e3049d16062f5858084d317ac156826881fb03f477345dd8bd2341a2d7c3db12990fc62ee82510e221adc3a987ab07e216bc32345cd803604ca2e0c3a9074e2afa226c5bb0b9a11341fc45919a4e396a2a8c52f076a1d1a025c9a700962832268c4db1c4912fe1ca8f6a896f0f1424b81691ac109de6dd8cbb1b81091e3c68d5683bb0774050899283bb07744c985a5147d077612389930c4a15440ee82770ec21c2c73984b7014a151c27d85cb0b7613443b684cf13ea12fc26e85c089a31dd43be87431f361b2c5748001010e269225bc283050208ac25b84bf095e02942c889b8896f151c27d85cb0b7613444f781db096e24d2385c9930aa209dc3b081dd0c4a0a0c1408247045626fc7398247139e137449b894903b626ec25f84af0ab227345748e470f0109de4c9870b04ee16944e642778e1607741418281048e264c13b82850ee2077c02c8a090b4a294a3b8c70b132616944cb470b83ba13ec123870b0ee21ec44cc897b12ea20de297854b0eea1df436686cb19be000404347b183be016450489b91ce634d23b8c9cf12ee360c4cd8cb91aad1c2e0ee84fb048e151c3128283050208ac2e585bb0e16133c7dc470b89f6091c4bc870b0ee212dc4f78ed914111dc6123854709f616ec2e584d112f239cc49a470b92ee0d9c4de45c1848e17044dc89ef141612f438545c184360ed429785790f021b0c3bb89e1133a390c4d04551848e264c2d385c083bb18944c9824705060a0413b82850ee2169c2d28a4f13962654526821b076a370402c8f470d9e1b544bc86c30eee1c2411a8d57136a3ee402984af03ba15446e2820305b227ca3b8c0a913251c2e123859114a232c4624462593261694123899303a6286413b828303ee18943b08837142e1ec43b8876d06b21df44df870b1dfd285e5058359143520de52789cb106e285a50cc5a71325282610d83b51e8d1ec64de883713e91dc64e688371431189628a85c08bfb12147204307874e14bc3ba87430bfa1df438586cd04361e4466f8097046a3d4c1838f7508da18fc31287b08c3b0e9c29785fd0d9a086c3c88cdf012e08d47a9861d060e3dd423687458c7e1ec225fc04f19fd129e25387710e8a12fa4f3c243049233924c9cf79143d20de02f83af04363d1a123c597048e167c5154247906e091c2cd828304ee07dc4f38a09132628a404e89cb00b20ea47b489791e913da67dc84af1b9f33444148f289413279c41b859b141226141b389f893cf029c12348378146091e6e789c50b36167c7dd89ab042a3de45148837141a017c1d78de31e8e1b3c12386c30dfa28ac7b48086906f166c6e7859f1f7626ac7bc82830502089441b485b99763bca41bca29042a09146a489e7009e247c040883710b6276415e8c1d040a28ac2c884b513f13eee2cf859b1f76269c4ba836913693eee2cf8dcf0b363efc7bc8fbb14521ac469a4fbf8b3e373c2cd8fbf14521ac469a89849f7f166c6e78fbf1326272c01c8fb49f7f166c6e7836912ee25ec2c849e1810e3a4402189e08b2333443ba877d0d9a33ac3658591010d25ee141828104ee0a144ca84b512f5360e4e584b51379124e2498d829b9f165c7df4d0d8e0e1bf46e742479ef2091c12181d303b6279c0278d0d03653efe2cd80a1013e086450489f89f7b140c46a4fbb9ef226142cc899692f3381c141828104ee0a144ca81db12f13ee60298cfe9f6f0ea47a34fb587521b7a6cbc6c9067e12141f38d970aa11ac610a89c0867f010c358833e9cc30ce41bc845707fd26b61bc856b09ad06de02781b691e323c44d68e6081a700fc0694f5d8a5632b42904da79386311a0dbc1e3036d1b6e5638f5d161d034e0a48db30db6) (q (ReplayFast.packedGroup 6 0x12f47bb86230fce07fc49b87de85e7062c2ea87970ebe3cf433f81dd0c0a0cec1988339066e191c2d5861b0c3e18842a385cf024a27741f386b70eea17e438c8e4b09a60f343fe85a70686315a15fcf3d1192201c43b844305260afc74f8327104e0c0c3b88866857f0a4c397872d0e1e1d7c2f1829d8c4a191c2d5861f024b396c2dc89dc81af04940d2818f0cfe0e241bc8457057e23244038611110a211446a8443060222a42ed82f301ae1eac3e8878b053a0c9a15fc38906f2063c33f8457024a069414f85d30afe183c3ce879f0ece1e2c2ac82bf0bee0f1418c42bf83ba181419d83391a16173c30d82be878b007c018833701b611141e28b9f0f96031c4504559853e0e241bc845701ae3a7c0b7881a878b110c630835709210c663f7833d0ff104960d2818f0cfe18141c483791c963d3430d866d0c6a115c15f812481af035c43842bf86320afc44143198ba60a7c2ea87970ebe191c22187e7057f0c0409141258c3612bc19888c9100e22142218301057e1f4414e83270e561cb4398871f0ebe1d9c40a85ab092204941e68e5e857f237419c8337194a22ec1a28c6b02de119c41341c780f63a6a0d2c18f0cfe239c14f85d50f2e1e7c386878b034a0afc18c81c7110d0c6614f867f0c0a0cec19c86351a163d342f98879115a178c40542bf8cfe0b4c15f88870632252215fc2d5107a156443c41a58cfe239c14f85d50f3e1e2c19d833911ae0cf445681a510f217dc6858887038e0b5c40541c786020c9a0d2c29f0cfe06941938303060221ac0ff8886834b0b84405418f83ba063c44c8f690c52214a0c7c88f112e18f42e9860b112215fc2b787950f2e1c343af818f10fa0f14436418f8ede224419e88890ba60cec1988339066e18d468583190bee21bc0ff885d17a60afc0c784bd105a08dc32285ab1a0a1c1c30f88930e7e071c2b981a48c17223c2e9863d0c0a0cec19c8e4b1126140c30587970e1a1d7c3ed86351a163d342f9886f11120a6435b87ea97a70b4c16547db9132174c43e87db10da156441e486d85e6110c3f547db90fa188c437886d1ec621bc43e833b10da1f6c15f88890316374a0ffc63503fe1dc45e948df866e270a2bfc4fb0a1a15fa314c5ed0c511846302833b067218d46858f4d0bee215a2bfc57f1b3d175633f85d5142e184446b85031c96237a2acc5591b79215e4548845867a23523e6c33d0f9921062f885ce9023214442b88411022211414f80ec9ed317bc31448b786b62a8220bc45d08ca105c45b473f887a1cfa7b3c3390bee0fe26dec1ad1b793b9e1c583790672151c2b284c71dce16aa7b1c5471eed17662ec825289fb0cec19b887511c60e1c27d84f709f936f619d8dbc9e9b0cec19c82431ed932e63d0886d90da32e227ec8db09fa234a684c51d1a1132ee19d8337197509f613e828d03ed3d1e1c4833907020cdc207841301f6120a129c29904a609b220bc339066e03ec20b42a582ca120a14ec2a5053a225a79ec5df0ba621da6d3c3371b4d367e6898d170a0e2372686cecd185934261c58379067634242f381a70ad6133a45fc467117d21b617182d910d9342619d8d0c92f70a146cf45e38bc625ea15bc2b71a113cee1dd8fa89b2b0e546ca4069844201a2798c06f1e991db61df876c9c5b35fc7b84e1f8dea387a6cfc27d1c5908fe199823e996f0df465b4d219e3e367a24ac4951a411ece0a087b29adf0cd46b7451786760cdc28b4e459c8a22821ffc3390bd20ffa77fc51b0ab2069c2694ee788760ffa76cc8ad067a235a725c50f0afd22be46c833d115d391e117883290470cdc74d481b90460cf440d4e45867a2302720c8d3067a229a438c3390bee0ffa065c0cb10e203143e3445987120de419c84590bd20ff271ec5ef06720fe271cc33b0bce14642674ddd868a236a6dec5f509ad364e1c485e91cc1363e0bc845686270c441894d83803e009c0ba807a9aeb17bc070408d86f2007c0464d61866e33c22bfc33b066e15fa69acf7913f1026e0b8809a8aff15fc2794d278a16143446a4d1786760cdc46884f7105d18a630286290da5189614986249a2713fc7de48a389fe228a526c217149934362f384d490932144281884899f320cc0c7887499e33be45474ce5875e1b7a670c52f045933166fc8ef497a70e245e94cc187120e047ad84869977072c27c4cb990de0b7443e48539c72222241ec83d05b2214a5efc5d70c1524662f684ce8bf7007c19c8031022a3cea1e2c7eb10fa0b7c44c4109878a01fc2188dbc81d703ac15281090bf5245e033834e8dc7245c16a82e312311236040842d1b95041624686e302092f4e018813297a305947544b7b81ba38f406c40b982be02e2597c3b31ef91cce399844a95d3331461c4a53885e3c9a528c1e5149f25fc61c4a4d842a2d4a514cf7913f228a41b389848447088c05540df8e521de406f4a1b8766106c6644a099412086c0008cf08e8f0ccc3a34a19860e34aa139c5d3024617ec1398d1687bb0f741fc4a178ba617ea4f9c53512ed1c860e1850503c11bb63768720932f01b41aa402980b20ea47a440198052006406c46db8db60e144cb47c1854a27ca065c0cb018e1f02505cbbd17860d5c5e449f595262d2a4f9cd170c1d053e06285df05ce053a4f7c589039e163a4efc53b0b2a16221fac3f507ee363a36fc2150dbe) (ReplayFast.packedGroup 6 0xb32076ced518c6169c1ac8c90811b035c091808d031e09fc129801f004e0cdc2f680ed10260a4c74d824510a90a4e1c08300848b007c01383371d3607be08a807a81db0a7c04685291e3e063c12980d707160cec1c083370bfe196c32682d512f23d341418f7909f2163c1128099050a0ce419b8299082607bc34b881101d907be1c48381090e0de41eb82cd144d023614f818f04fe094c06b838906760e0404682a303de203c18185ed09ae09143538f470525091616a8697071200c419b8173048a04cc67a890085ab0a2c14089788547035c09182a30d4e0cdc16a42a386f20e0419b869707ae3a6a046c29f031e094c06b8337099207b4091808d05aa1a9a046c37907021a5c1eb808d1f390a7e06b812304a60de419d8381066e17b426782a312f20a7c62d42a3831e28ec0e3885081db225c444888b113603b440c418f81ae063c12983030bda0cec2af84d7034e007c013831d00f605dc35340ed854603b218ec3371d36035c0c784a50d4d063e129833b060617b42af84d7034e0de41c0869707ae007c0138337031d0c0e06b812284ff035c09180d7065a1a9c12985ed0676197426784d7094a007c013833702ee1e8c74d425384a602a413f429388fa05c4166829284ff094c13f838104a60c061bc829f894a0f5a13fc3370b4e39ea129c3371d36237c129829f0602181c29381ed00f209fc00f80311c7a3a7432f8e04860307fc129829f0bde0cec19c85cf0c9e38f2179c33b066e13ec6938d131b3e345c27b850710690b7676a82cd859a233c45f882a859b0b34410846510390b36234846f11650a7e129838906f20a7c22b8273866e09ca14fc337094609ce1fd85fb1d35094e19b88571c820b7476c82cd07aa1a740bb88531df2094c18c829f05ca09ca16ece410d2a0b3672280d7115e0ce419b826d081e0a4c23288b5067a2272149c3371daa02a4771426d87120e047a3847c84cb14ac65d852082471a7c0bc86a081af048c06b826c84a71f343e341a58dc23bc206bc1230716035c1bc81a50aca0e0414983d7057e035c09188d304a6048c06b86050526099419d8339059a0b742908cbb0cd6173c2fb84bd09fa21d4173880284a7048c06b81a50c0a0a4c132833b06720b3416e8521197619ac2e785f70ba21aa40ba88e711ae1f4c43c84bd04a6031440542dd81ae0e041bc83d711bd0b3609180d706f20e041eb83370a56270a149c0d702460cec19b8293050e19c427c852105990a4e19b829305ab129474d42938246035c149833705aa14ac16642d5866e07bc166c4a513850a4e06b8123034a0a4c1f3838b06f2159419d802700620cdc252821913863a6c549852b0a423d740f681e700f213e4337858b01fe054c15f82cd06ae39642c88bfa859b0cdc6878bf4857f0cdc77d42b391ce094c43c429d8c8613f2149c5bb06720cdc1fc8f61093e287a0d2c1a5052611347b44293824609b606b8e40834b048c06b81a504cb0e0406b837907ae07fe19b8f61143d06967b48e408247048c31480d706f20e047bc81a50d020f5a0d2ca1f0c51048e19d83390246092c0d2817904ca09b40ff88a90be6342c17d41ff84da099416980d702460ce40e3831d03fe030441f88ac838f0cec19b84fb0a1a140c0e3883283ff035c09181a502f20994169826d112a0cec7268387063a1e5c0c580c10ebe0a4c0ff84d70be6229a149c2d3095e0e2c1bc84d30a8e15ac10485ab0e9e2c4a0ffc33b0672151c2638ee703fe342c311887e84db035c0d28179112a035c091826505a60a4c471826d0f2e1c342f1880284e301e4159426581ae048c0d28179095e09c4473889904ca0b543d0888684e305e413888e285330ce43b54271849612bc65c8265866e3eb460e849f066e306460f835b06b22a1c18e80a50e9e2b9a122c4a51f5a30720e3c4f711b5069606b88e501ae1aa419680d711c6048c14c8a170f3a1ad435481a506ca035c0ba87cf1d4e05c441241a9865a1aa20d2c0d707020de41eb8123183a0b9c16e87e70702035c1bc83d7183a1aa4302833b06720cdc12286351a160b342f98d3f138631dc68c86431df5048e06b887501ae048c346832d054e17d41c0837907ae007c013833704ca06a40c7c175038d048e06b818f10ea035c302833b066e3d342fa866b024606b472b825109a9048e06b81a50245094613d82a91a41063e0c7825101ae21d2128c2d301ae181419d8f4d0bea186c0d281231b7a06b42a384d509f6225447181ff8ba60a7c724860e834b18147a6866b06760cdc6538cbb112a391c432418f81ae2392091c5f507160de419d856b135a133c0d4852881af1a2c34481a5031e035c17182d905ca181419d83390fc61f9c31a8d0b1e9a17dc18c40d7834a063c33f80d71e7a0afc14f81230fea21cc138844503fe3dfc1c4870d0ebe18941288645097a030446085f31cc107fe222829f03ba181419d83390c36188c2e788830be615fc307879f0f160c9c0ff830310c509c614f826d07e21e5c386875f0539048e0c781a501ae0afc14f838906f219fc22b8f3d06620cdc2ea87950f2e1e743b7875f0ece0bcc3f18443024624dc248864704e221641b18357079a16b430f86211a7213846c88c6e85e7063c0d280d7057e0a7c2ea87970e1a0e241bc867f08ae3cf4312825101820bcc221843f0fde39842f9857f0ff2))) (q (ReplayFast.packedGroup 6 0x87c42d8dba81f719346fa40eb813a2c12072c2f70535035e0ac83b3028637a2065c3df07c2386427a40c7962a1c4c55b40c389be0bc43d7408d8242054437682c080671d547604031939e1aa200fc0a715e1005619d8337002a007c27d80310b3e13cc046803303a6367c77f8848811b00540468685003e13ec19d83370062167c27983d50b4a38e4158826d1e8e312c6228c2f059a13741154033803e00cc286850511b900ce41a8503106100c6065801e804f14bc183854a803f00c404f8027002a0cdc00f80330b3627d410d80c280670234623401f806600c4013801f011a0054623809f011a12742d0859b18920cdc13689f50186199c14f4033811a0cdc61740318396009e04680310029007e00f8015011a009c018c5a7188d009e0468c38803f009c019808d188e0f2c00a808d0b42166c62481cb0186027c0468337185e14bc1d2808d06620d145a5801f0436117c1e740278062009c019c08d188900c600a8339066e1a5434c869d02e6103c40e88bb117a1fc444582e50fc9009e19c8337004e103c4594027802a02340188c49004e311c2cd8c4a806302342d08c46804f122c1e5808d07120de44ff8c430396115c04f863d14322d2a00fc52f075a1d2c3a687850aea11ac6b7401580661294063808d002a035c19b8c2f003e009c0e5807b0a2e00c2063c17700650056019817701ae005404688a711c622e43e781c70bae2f7c1ec87970ea20fcc063880281af0cdc0198339093a103a019c03306f20e041eb81ff011a0e2461c80d7034a19f43278f4708fa310c622848b118d035e1bc838107ae032c19b8ef9002a0ce447188a7118e175c5ef87970ea2035c45c84131e0603943e087ce81af02341ec83ef0882200a065c08d066e250c6864033802a0e241bc8451011a229c463803311c9030e0468c4a806710fc62140319bba22e200ac08d0062035c0ff8a0500660ce400a83fd0182032c018843b003e009c369861b0c9e03ec40188e5117203ac03d88330c0221d42ef80c281d723940398d0900f2238c07587ce81870a5417386471da60ba2019c031002a02345008a050da603ec065864f01ae0cdc6178c3906ba369c0138339018600cc00f88b9068a236c28b807b0c0206e40c78bec81f70ce41c08337081e104c07d866d1abd030e132866b02450056065803101ae10ec046838b06620ce419b85d10bde17cc2fb85e907ee37cc1798da704ca14ac24a807903da103c15f87cf172230e462289ff185e280c5f683a5008a239446988b910ea15242598405068e030c0c6824d0d7200543108374839702346b040cb8062035c19b80cb11e1035e1bc838105d5032e018808d07020cdc2bb8cf0806302341c58379067238f414c83f907f63d9c2b285e90196312406b8031031603042e8808d05660a746214031803e00c40fa8521039609c470440d7866e25042958e0081970ce41fc85e90532023406589410a56311a065c33907f20fec00f803100f23822046c26704e60a8c06b808d0d3209fc1c4837906760cdc68282d508a2391416e80cb18ca0b5413f80d71db2023434c8e45066e0a8c1c4837908a20cec68282dd1cfe10fc34283451e8e2272065c27f01ae3b64065833706ce0d64451843f01522a5a16ec27f114a0cf446842d585461de404642b191b213fc470427384e60a8e06b85a7019509ce04686990d0a09fc1c4833b0066007c0138381066e09cc2d2859f09e63d1c3948e7b08fa06e403d8f59115e39144348337105e22d4468834508ca1414638429f80be338213fc27f04ce1464046426784e61294133429390861d2213fc01f004e0cdc0468e7b0bce136467d807a84e7035c06540eb8ba603aa133c0d706f20e041eb80ca839307242c642459eaa2e92064c0c90bb1035e04680d706f20912129c0a7161d091634883810d1e0f5a115c4171185069630185e50da5063e67c88d281af035c19b8e9b011a007c01381a500f60ad405185e50c06063c369862f071200c430c87830ca2193c0f68e050b8a04dc36d8318834b02341c4833907020cdc348816f022608aa0c7c08d07120ce41c08337050a069404f818f0d2205bc115c48308260b720c7c1dd05060a041c5801f004e0e0403d85170b1208ac739886481af023433e80cb866e270c0658823011a0e241bc801f004e035c03d81ed0c8209a44de85fa81af023412280cb0bd60cec19c882307120e0419b811502de05dc3008f5b04d2160423f8ed5059a1a1468582fd035a3902065c2451046028c046838906760ce41c08031066e032c08a816f02ee270c7ad84590266184c23f8ed5059a342c17d88b101ad032e19b89c3003e009c411807b011a00c406c845907fe0cdc28e83190196063a122c08d07120de400f8031066e05e40ba84570d360cb412280d91d3602340bc8d93071200c40b8813306f2115c6c180a31a1222c418c4245865a05d404682b1003e00c42f5826704e6036a076c0ed06ae0d9454c40ed916e316206bc7f10fea119c3eb408d848a023412980ed0aaa0cec2f684cf0b4e146c34a80d7003e009c19b807b02de3d1c66082dc848b023412980ed0aaa0cec2f684cf0b4e208a0c7cf0d173903b6076817501da035c0bb86a281db023412980d7003e009c19b80ed0d460f544e18e9b0a3601ea076c08d01ae0e241c083370d3a3d1c23e80ed02e2) (q (ReplayFast.packedGroup 6 0x30640a6810d17861e4c63181cb1f1104360a687c51daa122c20d810d07ce0fb41208b968257011409581f1938630b2095c045021e04ac022836318c904ae29d8b47186a2fa461880411a92084c4cd85971f12122c619410f96022bb2076c04518a903ae02a825d021e3b1a061c5970cba2732038c7590349018e0278115048235dc0b1806280a33bd4045804117d5011602280c3040e0f52023c14515a101160238045018610141ea834101d60e7429d807d078609c421785951d9e0b54028809d00e234645c582dd0be217bc2f280dd01c2148429581f103f103ae0028047008a030c313840507aa165415e83410a7602741ab80ed01d60aec6f182150d9e1bf40fd817f17f503ae05a805106d638cc0b78383086e10d4768807101d6382413d85cf09c60d72076c12b000a0d040768c3c8257001460e83c9028a017c1d7812a8187087c18b4047808e087c0618335013a0d5a19ac005156a269c0a88348808f011c061c21f081e0fcc0028b0500be0ebc002833501862fec54f80771739104e0518b04881f14ec1cc821f062e01f413f800518f2087c1cc8405062e00141a0840f183a198c10489cb11e1103e09783c9800a0f245dd4405843e0fca03bc03b00ed0f26002835b14e1087e002821f16ba00141e443ff870a05045bc43f9807e39b210fc09f043d082e1058f94843f3aac10f43ef80720f4e6fc808681d702d4702407783b23ca42da80770da101160028c7701d601141f783d3000a2e3a1f7c045198a03ae075821f800a30e2075ceab008f001461c8341013e2a4a022c2bd01d60fcc18b83d507f2011c10383ef008a017c1d78005066a3ca42da86d1151a076403bce1f00ed011e2ca853b000a087c1ad8a71083a011a10fc39d0a760014151835b1542106c023c21f07da0e743ab8737008e12bc5c585690c7a0824225814b18390fe60028a6506b62e3a1f9c0a3062d03ae00280eb013a2d72075c00501d62ad215ec00518ed04ae15e815902550fc63d08e6487df00145fd43d5800a3b3463d43c9998a30e219dc33b1e510e8e6a48bea871b027c5ae435f810202d401a435d9f4a16321abc00516b90d260028d8d14a90d1e7038aa31c0e076c53e40bf87c602fa18ec3ed158d0c5e0028b04802b0acc00a8a5285df328c35d8be2859b00cc78c41978eb20de2002c35f06ae001454740f7871a0b32002c0f7000a0d2417740f786ae0ce2002c00506ae3122002c34707aa0fbc1cc80050ae20bbc1e5834107460d740f684c9063a0d5c6098141141610b405a80f7062e027c1e4819687470e8c00243ef87aa00141a3835d03da132418e8357074614dc62182ef066a0e2c1f843a380e60bbc1a3818b07460cd429b821701121b2436086c30e121e1435987190e9608cc7a989c70af63a9478c872101d3118407486f887ab0fbc17783d51ced0fbe1ab8b9087ab1b04366800507960d043cd83ee859f1e1467b400586ae31241ab83d506ba3de4167805f011e0d1c26481ed05de0e8c1f98a4d1bde3ca436786c30dfa021c73b8005172a07ec18e82bb182e22ac0a08bbe87e70d1c1ecc4c9060d0b3e1a38341189607b426482cf079635c44fa4393822a0e4a1eac3cb06823bec1ae835706720d1c1ec8c4305de0f5460943f1829a05240a18c2117622e121f7c09f13e90f66264820513290d761ab835d188d0f560a68dee87a705246f743cf87ee14fa137c20504dd0c1e1cc8597060d0f361b28a56878f10746da431980363c02177c2ef06310f1629b8c2a875b308458f86bb164909be2cb826e8727063439a8f5f02ce104a1c7cc8f091632521a3c357068d0e2e22d881e87133a4436486b31e9d0e1e32686a087031b0c37e874286f3190c7bd8d42868f0d1c1af809f151d0d1e1a38b4a86eb14ec38543599b923e221a3c34717da0d2e6fc8e9086930e8c36f434785de2bc2166c05f0d9a1cf404a82cd1cb10bbe05182ee868b20a4114434386e205cc2e6433b9ada1b5207bcf0b092e059475480f709010ce604f8b4a866f106c2458d891e45030e6ac80b5085a0e6c028816f02e6036422b80c31c450cc632d892313310c9e705897085bb0f0c16e84e31ca50b561e182d4863b08143fd431986ae2bc216ac4310a8609c20a8c3c7073214ec2ca82b31d9e054477482d4860f14ec6f843038dfa38ba180cb3f04322fba179c54504e10bc605a8317032d0bae1e18ed11aa50ba610b8e4e85cf006c73442dd87860a641e18ecf19c609c216ac6630ac90b3e30386030a4d0b360a982130691042623a84790d4d005600a8108858300542a942bf802a0f4a07cc01501f103f600a80fc8567005467342b1802a0d2a151c01519b50a7e00a8f84853b005429e41b1802a06c2030c01500c10a6e00a879885330054315427f802a3a4a0cbc015032d09ce00a857c835700540d54271802a0e4a0ccc015033100d600a803484db14d46638d6b1969099e214842b1e4e15b2132c2051d75072e10980b082a300542ca839919ce0e3c0a8412f842a0af421081591c1a1b3c37386fd039604ba115c537043638bc3598ceb0dfa1b5438d87050f02394466f8e0d084a3d4c2bd81570e89087e3678de283ff160c70240d181a2002466f41cb801e07ea095cdd50255071e31c82ce834b106c2458448831f181c70a418d884e1bba0a8c20b1d19048e0a68da48243) (ReplayFast.packedGroup 6 0x23fa08bc76d022d064e337849d0d4d06260618a8882a317bc0df40ed91f2108c49540e580aa0bd4148806d0f4a0d3a061c36506d23052028c0e501da01441ce807d0a760efc70c8151053e10a4061859509ce1e240d2836a82a3014471a8051018601f41ce8e19031205440358192831316541df853b09ce1e2403e839d1c3210cc21a8189034b0a1414189528187030c52780e5818603940228a951df20396028807d01ca3de41ce853b077e386421483c90b2a3b3c14e8306829704bc53640e580a238d407280c3008a052c53d836517d1052e028814b1ef2097c0e3414b8186052c072825f14b62a045418a791e461d24366874d0e121d2c37e83a5042a3ca411a800b03f60b5c16c8336831306940c48192834b01f41ce8e1900d606940a840e580a238d407282ed0076097c0728045053607d41d4823085370d94608423180b207640bf8215046107d61b28b46839b01647a440e5818601441ce80e50546097c0c981e4838f165c0e640e58186014412f8347032607d40a5807d073a38640e3829b0596076c2cb8933127a23e416d82d705be24ec49f8945054e039214dca5d184229ac6eb829a832701f41ce8e19077e14ec071859503250d1e12f80511ef20f240c4c07d073a386421a8437077e14ec2ca8ecf1a320622165ca63155e04bc53b420b8f4204b416541a580fa0e7470c8435086e223429d85951a323a345c5807d073a38642cb853b0abe1954105414b8b2e052c12f805100fa0e7470c83bf018614ec0d281e480df01bc1ae41cd877e14ec767807d073a386421782d506ea19bc2c489ef09da08942e783110caa1a842f38b8a834b038c0c9c4e702a207341ae4151877e139c4ef83550c6611da0a5c59700a23de41df853b1d9e01f41ce8e19086a10dc0a883471a32064c2fa85f31b16052a0c9c25f00a201f41ce8e19077e14ec7678f79068e20ec254839d00fa386421983bf0a7610d41ae828d08222b020a5c36506d23054626814b172505461df853b1d9e014403e839d1c3210dc2198f79032615a444f85ed0c7a20ec78d836502a1064e028807d1ef2030c1a381931b3206921a3c25f00a20efc29d8ecf00fa0e7470c8f7903132e2c0c48655107506261df84ed095a06241ae425f813a0142105c3bf1d9e20ec3b484ed095a1d042c6802f013204c20d2ce0711f1054629d8ecf1ef210d441d8d190952163410981510752016404a86cf0eae0da462781a5189905461b48b5080a305440288bfa83fb05fc0fe405180a20544076405182a22c1402880e3042605440618041153e021c36487091e95064e1df853b0b2a3b3c26384c10ac2060e41d8e1880a31014061815100820fcc546805103062d22028c3f302a20d1c24689f913fa082c1cc807f05660a7c2148051070a2e3c78d8f071b46329412f83f701b901461f98151068e030c5468c3f00a21b2437b8193060d082e105834782a20d1c582418382fe08540c18086832712bc0c94347818605441f98c3b151a30fc6ab86c90d821acc366834707462d2402c8e20874705441d18f82868f0fcc0a880c3151a355c36086cd187a0d1c5978b48868f0fcc0a880c303ea0d1c207859707aa2eea207c15107e601ac61f83bf1bfa0e8e10983a2880b054458240d780b2035a1f9c0c312fd0bb602280c3152905461768f79018605441e4c0c303c905460a880aa86d714ec2ca8ecf073209c4774830685db030c1768a7f06ca0bb45f64357902e050c5d642ed81860bb455282ed06ca310a176c0c301560dac176835701860f241f98f3315510fce1ab836b07e63e0c1098f8687e70d5c1e48f3319210f261b58357018613ec1b481f5079234747c1816114ea076c2cb83d5828623e21e4c2131a910dae1b5836515e10dae0618a5686af030c1ab8365008a30ba1abc0451529030e04f80c285db20e474842bd9286270c61a410d821a2d1a061c0a3018504366088bb9025e30ca061c0c316ba030c0868b0517f63a8c3be8c7a818704340618ea300ce0af43318809091a0c1c2cb84a3065a3b7c35286a909aa136433887d505da05ea15ec20b01850a6e1d48159042a39d2061c10d01863a8c0e5cb6b06c62d2a061c1cb057a0434061829a8693050c7898eae81873a8c1a4831706c6301c5ea8e9102861b043c980c286933de47518349062e0d8c5d183ed0e76030e0618c908693013408a8d771e5a090405a8e0902c6057c12b85b3037e0b76560829085370af40868ea3188e1df45f641cb857a043414d81cb0692043415e829b1696072e75182dd062e010c1b18c0718462f54748814d0d821e4c64881cb06e90b767518c43188e2fb402080870d82304c5de814d0f263524622821306e90a6e08682bd05360b721a4cea3066b0d8c5b5429b9d461f1414d831786c6322a14dcea300ce0d8c648848b08363eac5d1876d05350b7615e8c430f8a0b740438089008205345f242dd8d861d2c7918c44857b0434751821f91962bc2086c0ed043e04347bc8045142a266210fc04503e2011408789c302572d1c61a877d17d10436076804517ea01140958afb021a30ba0fcc0db0092074c173410d808a0434630804516aa3a4436486c10d661b340618c6303f23ce45e141f98cba28547bc817f042a07ec76d82bb02a604d421a84371a323b5a086c04518c201145aa8ef50d82010c2ca80450a76))))) (q (q (q (ReplayFast.packedGroup 6 0xd2025cad3027a2b1a016c31301c9007600e83070029007602884cd002a0e640c3801d05160a046d1802c803b01442668015030e00740258a291b45012e00a8399005b00b46e5401d877e14ec147888d044a164a00ac051002a09bc028801d002a08144234035877e019c0cd876d023601ea00ec05114a214ec1df8557003a0c4c02780671a820dfc0ba80b2803b0144528804f00ce35042ae855706f60dfc26683bf0336005401a86190d42276c00e866b0ce20fec01781851e4e38a414840358aba014400a820504aa0bfa016c2b300fa02aa00ec66b0ce23c9c036803501760f8416e4015802a00660518a50802b165c00e80510032133477e8051003200b400a801d0a760efc189817507f6133468880b7116212bc0c58045009602cc3f088050fda03243db40b7809e020448f80b2803b165c1df801500ce066c0288019099a007426c81770eda35440c986a7065219c408d401d802a00b400c8051077e019c0cd84af008a14ec02580b7026e07a40d586eb1aa202cc1f0801d0f763e447938433058e04d205bc08111621ffa025cf79009634d44e88a2481670efc033819b009e01ec6a8819d01fa334a016c59700a2006400a8067017e14ec1df819b0486013c0d0835f025a02cc3268f27016e00b401a40b384b606b412183bf033614ec74c889f06fe06c405b80b31e4e06fc31d87bb0cee0b7205fc019017e0052061c901183902fe028804f099a04545bd40158b2e0052012c7a101c9006e00d8cbe802b00540288019015601fc0358025145202fc06182230361030e0128051003200540558a29017e22c429d83bf025a01ac03f8ecf0186157416082991e4e0f7c1a740c3834a06ea05fc07f077e14ec76784cd030e20ec0b0888105823cd409987a10132006c01780bf0b02344435040bf83660ad415786a0804b14ec055825f00a20efc7678019099a01547c68025022e096c5bd40158a760efc0288187003213347678561145202fc0d7819f015601fc0358035044602ac29d83bf003215841598051033e01fc0d7806b006a0f8c0c384cd1d9e28a405f8015087218cc4f7825f035a069c0128117064e062419782b8817f02040c14099841618d416389ef0b7900ae3dd8d50803b07ec67e4019803a00640288187077e14ec2cb8ecf02ea026432a864d1c7602fc027806700f233fc0dc81b50dd635442e7802b0ac6032a05fc0990c9a19541df853b0b2e3b3c0288187015628a40bb816f00fe01ac68e85cf04421ce40da84d90ac61a9c6d5858707be0d5204cc3bf0a76165c76780510aca0dfc05f804f00ce247c3b68d5101e605dc04c40bf877e02ac0bb816f00d6347435286a90b0e0adc1aa40998d4a1aa43388d7c803b165c04c80ff003201440c3801d009e019c0f489751aa202fc4588f910a760efc3268051009e082c0338d5103c6195476781870ffe247c0cc85cf08160cac48081ee817f0efc040891f01d9007607f83bf0a76026400c8051030e02ac4a6827d00d61d0409880bf1452007415482af1202030a05fc07f0ac602fc0cc413181da058412481308133165c02881f7013103b629d8ecf0caa193441d820b03a1026605580ff077e14ec076867d0d26163c04c869102f503b61df853b003201440c38ecf04be1d040d188b101da24920d1c161110204c421a862d0492210418c40ff8b2e03fa09bc1f700a103fe028856714a2019c02781a314a2027c0288567009e019c29d85651a820dec1bf801901fe08c402881f714a103fe1df80670336013c29d8f35026e0c6466981fb01fe04d209bc3bf026604dc17a8d1f07e1097e1df81fb196508c60cc82239f2235420fbc067009e01ea0fac91d11f208bc48541ef838e3072096c7a1025a33d205fc0bf0565072617189108187030c60e40198b2e00620d1c1a300f5071e6118363182506fe2188d2483773ebc60e419b8c12218208cc1151c3904460fd8ecf17fa03fe163820a81cb27bc112858e81b31aa43358df480330efc29d8ecf00a2061c00c824304c2036407280b70b9e19dc2c783110e520e1a072c051003214ec072806700aa07bc0cd81a3006a0dfc2b440e581b214ec1df81fb196602aa06cc0190486014402a83bf0a763b3c12d80d901ca045476240f19522249c6114047808e3072072c25b048601b413080550336334c0d1811119de15a41bf80b301f206fa06cc0190486014412d80ab004b0efc29d8ecf00a2009405982911c6e13c42c6402580fe039200ec27d038e07da00cc05100aa00641188055077e253400e401980a20efc29d8ecf004a036413e81f5183a01540c385471f1a045c79680191d9203740238023005e02dc0c48cf50376072407f85630bde0a642e740d9877e14ec767805100aa33fc0dc81171b01009601281e303d23cbc56a806700aa03c2012c05519fe06e4017818501b20464713401d804a06e400e8189128224920fac3bf0a76014402a81f503f6088c118c1151d9200bc08a80dd0032019c1df853b0f1235440a882b10aca0dec238422384f20a1c0fb8025044507ee18f831b0b1d07d60288f79077e14ec7678055022e3b2401780b30372334c0f241c99d9e0cbc19581c7995a072207fc6e31226243c48a82c9121903c605987a5022203c407f40479796011c58341bf837e03fa0c4ce31069d030e0c480c306c62a120d2c90711fa) (q (ReplayFast.packedGroup 6 0xb4c321895d001a2582063cdc7042a1b3c04b400d8b6e2462003c12d000e003409180c7033e0e940028c311516122c0f54123801a001c09680c70246067e0028aec82470e940028c310916106c7918f25133a3d94091874b171a2fa401b8c110d86045412e8f2d0112050c5dc40c7801a04b40038219018e0ccc0028afd091607da063c3a5008600140f88f64801b001c096800d0432069c006812d04320622006c1a1000e04b45778c2d0756027c36f8b48800f0034587800d000e08640cf812d0916031a006c0070366067c09683a506c6010c77a8f650d921b0424587090f0a1b3410c800d16ce323c5168a2f022d003675186df16e1001e0d9819f025a001c5798f230e92027c0068ab0800f06cc0cf812d074a001c04f86df169906ce7ce819f025a08945798f230e96106c24583a51caa06cc4624225825a067c0038c42844705243a783ed1ba1067e0968223033d068609682230312068452a4223843230e2110c00518cd082e3538de7063e05ea103c3a509163c8c4ce874b0702303a0fbc0050a6a1c4c1c58b5683e3122c63041c985ca0722013c0271559001e1d2848b08363c8c7b2874b000e39520f7c00515f507ae01c8f64817b136c05e41e99a5618f405c41e3961e2c5c0e8c52f071506fe2458aa48373083c4ad41b38dfa39540098e4f015605cc6db400d883614d450d800d1cdd068655a8059034106c635486a50e5219ac49a40e18f76361c07041af842a27ca091c14d1e56048a0d4c4a30cbe06a20d5c1831609069e55a8af900be06860d08b06834b083442541a3925a11a44b141a194362ad20ccc199160d067e0c48b0481870be4061419d80b2286a0ccc6df16bd063e50e8a2116ba045c63f418996ba060e1d986de825b31e40968363188904b60968c9082f30efc273876d1b9a3b2c1ae841107b63a220a7c0051daa30ca096c12d014604c209bc7bb0a9904b60988c9318f204b404f813716d104f650481d3027904de751813703da3254588813d843620dc257852509b638943c087870d861b5c3f94137980a325410d8b111d2220dc50486c9095e074c3c284d10a4904b60968c78826b12f4013413384363892098ce83188904be36487850e121b045038b4f0c3a3142096c00518c5045e297821b076a20dc5048cdf0f221e6c7288f530af2070c280805b061a378207ec6b30e1214d407e82151cc61e9a088c2271295041e72880ff8dae154207ec5350452085468d8d4481f3085c1c08d648117022c42186c081e72dcc3c98be081db013403d40e5842e01c629b80711e9d038e1498f22817f33b477a40718e0615ea030c53707150146482895105b62552022cc7f196230e2016ce1d1385009662f8c41161a33145b24015804a027c00a80451d09009603085950a7601441e180250cde00b2028c06100a2165405f81ed00e223d206cc6370259032e156825081930ef44bd40bd874a107a05dc3a7171102e64918d4e816f0a5c0a740b39bd6352a038c0250d26009402880610992165429d856506ee00b4343807103da14aa038c0250a7601440308595099215941bb802d008a005405b826506f60c4c76787a100e206f405c8e9b021901c602880610b2a1324012853b0aca0ddc01686870a5501b614780ba804b009402883d900c1009603080510b2a02fc0f6853b004a0f0c33780e503260dd41e1805100c213242ca880d0f7a011400a80b70c2601b4348864d19c63e9a036c0610b2a36b2012c05100c202fc264859503da14ac03086130c2e165402884c9017e07b4137880d0f7a011400a80b70a4a13a40648671004a19342e7806d107602f4711406d808a00540288061040e132413780b3008a0054030859500a2081c05f81ed099209bc05b880d0c2e149427480c90ce20094348853b00da0e0c0fd817b022a22c43d68c6280db011400a80610b2a014410380bf03da132413780b7101a185c29284e9019219c41448415004a340c31e806d0f7a184c32685cf00e204542c083fb06320f92038cef50d821b3400a806100a207b402785950a7601ec06580570426163c19083a102a6024c549406d985a30c45768c11186601b40388088819307b4027811b1d89009629d80610b2a0144264826f017e185c2b28377004a3b5c3098045002a081c0f6880d009e1ef405b8e6501ca1a9431d82130b9e03240868177019602ce0598ae481973bd436086cd00f6015c54989a51da9032605e8110817f01440308207015502ee1458225031d026607c816c804b00940968289013102de7bc8a0c81672bfc559812f159d01b6576814d186101a618c8ec880c3005402282bd03e10056028801500c2264c2ca83bf0a76139c3c489df1d9e132407181870d0219f4341858501b207ac0de840b132d01864c98015077e139c4ef866f002a165429d8051099215941bf8ebb077e139c4ef87891d9e081c75181870cd602ac00ec4e7077e01ac03483550f76066429186170c260a4420585ce802b005432d8015073234b4028801d009e0054246806d050a0a041418f7900c2247c51389d913821ac40b68225020d01b61df801d00ce066c0288015030e01b405986610ca6368c2e78067073205e422983db069d02ce03683bf003a019c0cd8051002a0e640c38307099a368c6c7406d802a196c00a801d0b2e01441838f95034e013c25186a50ce2) (ReplayFast.packedGroup 6 0x23203cc7c90bd20e6c4de842b065a197c25187c30ce20b4417d87bf055a05ec30c816d1dca0a3468f403580fe01e401a8027025a001c2518099017a29341138969169601647db8ef300ea1b54475878502de24bc0ac84690f222efa05ec005021a128c0bc81e48133297c0a58a8480ff001c00e839b085a26f400381f1003901b626d8f8e803b01e40968035004e001c036807f017a2bc432f84a3065a1a9433381a90f920e9404c801d1bca0bec12e85dd018e0e145ca8b771d0e1e041e240c7800a022440086c11e0e031a00ec0050cbe128c4918eef003a3a1205ec1611b5e128c3e481a91d7e3d6430b80d480ff009c578807f004e00d410780bd1209031e5dc8ccd186d02f605e81ba80ff01b40968007085a22040b084a3041e1e840d181b880db00d405540658e121e143668116803b197c251832d0d4a01fc338866b05a206c417e82fb0f7a06b400e4035814600d2020c713169500d604f812d00f2009c01a83a500762ac4566842102b2031a01dc6df169500d601d804100f204b40138007074a2bc4161842d1e6a03d40028065016e013c0368cd30069019636f8b468077009c0208007025a027c0328af1177a2d2c01d8c1280cb013c07a842d1e6a083c0d9892d02c605c44ab80c500da334c499822f1296347c13d8065030a0c2c0db835f1b3503165268110816f2d2c6258837141204f42858c468083027c0518079004e001c09680b70082128c32f832d0d4a379410682fc816f01040628041000a0b0c2168f3501ea128c3e4865f065a06a46ef8923041a0bfc1568291158230ba020c211109a010405b80df159a2ac457b842102b2041a05bc43b023e06cc482892d02e605c40b7895711d202dc4a88641041502de11d82e1016e2d0c50c8c16808300140208adb15da3a8c77681888083084402080df9826241405ec1411779010610881b3125a05cc0b8816f0422255c0d280051afe02f45f28b4300823ed205ec905085a03d417082e503ee25444b0804d04823d7c2f8844f1af630ba03cc027187100ee78786c11acd009e01d80271e0a009c10c8b6d004e00ec0c880a304423a8c58a8cb11935009e01d8079004e024e1b2802f84322982013c007005e04b401d8079004e0e6c7a18219012607c474d81bf06ca0e941998eb50376263c4c5822b14e5024e01d807903c9009e003803b00f2253c74d84a3043205e40498365097a262c013409386ca29fa03cc0a3005d012e7218b6e805f00ec0968219000e00bc02580790432024c55b87c907ce0ccc1b18043067e12bc5b589f503da3a8c29280bd16dd024e3e483e7156e0cfc25e8b3a809700bc01d8219009601e61b28a60809700bc01d8219000e012c10c8ab70946013c1b18043010e0014364848516aa2d145b58ea303562dbc08a82ab00f205d4695821d03922472025cab706c6010c04380050d9212145aa8b3b16d6390c7518b6e805f3e74017803b000e012c3e481a90bd207fc06f87c903fe2edc68381a107f9012e017803b025a024c0ff80df009e07bc46581ab02de2b4c5738159009623ca06fc04f022a037a049c02f007604b4003809300f3045425182ab02de01e449c820f0035024e1d28093009e037e0f781ab1195024e251842d1e6a03d40278043010e1b2436087090d9a07ac0a9816302e2024c6bf80de83d724e40bd8d3b05cd037e669805700f500be01d812d0432001c7ce80df005e0316251865f065a1a9404cc20d19560bf204ac63f012900be10884a312b607ac4968d2f02de05c448288e912ae00bc13181f712a203145c3402f9a5e212c0268e05005e1eec04c8959063e11944b141eb800a0e940ac8463175a2f0c5ee836317aa3a8c5ec40df81be07aa0ffc0431f69037e161842d1e6a03d4251865f065a06a449180df04d2083417f40df809a045405a87d91d8a1dec06f41eb885a3cd407a8211036624b40b9816302e205bc1088957120a00146bf81eb17ce2fd41b181f700ce301c02680b503fd07de17282e112c2254432b826a83d708444828005097a25740c48edf09ae12a46d085c90a521044320835312a20b8460c41b382a624e4251895b08ce1eec4ac403b807631f20d5c1ed1c3900ee10c8b5d000e06cc01d8219025a07ac0d541f18736128c21686af0f5e195c71180b5185107ae2518a9f00b23a6c0df8eb50a5e03fc10d822d083211ac23684611cfa24c478a896e837f128c0bc41ab835604b20d9c03b12fd002e6e78775001634520d0c91708520ddc4de418989a608444ae403b825a08640c48412800f001c624800700763232000c00119bd00ee01d800703423c120d3c1a717490686051812d0076001c0d0822100ce013c2458363192e07b403d811502ee0fec122896c834f018c5eb41a1800e04b401d8efb03223a8c1038b1483230d8c64b403b98fa001e0d38c43007604b40d081a7000e0274791874b0eee106c1d28ac91caa1d4c4268203168500ee09681a1034e001c791874b0e9a1ddc37986fd0e1206cc051809d14be2cd401d81d902fe1d4c11482371d6206445a1863d06460aec12582fa83670684564812c834f069c10c81a1025a001c0518b6706ca06fc38941a7834204b420d8333074a358c79141a1987231dc10c8b5d025a0ccc1d9841b0a6a08546e1800b143503fe19980ff1b8104de1a68ecb026d048e1138966801b))) (q (ReplayFast.packedGroup 6 0x2cc57881ef077a26ac1b18b13122e1bac206840909d6139408640b3865a018424e8045013e003405983bd00ce12741968d7f013e2804375834f016e13b42048d4d1b5902ce00683bd1dea1b2436087090f0a1b3405989171d461bac206840909d61394086823912e6271408b8a46821b35fc7b940b386c603ec5b5400d800a03ec5aa400380c2127421d800307f601141cf80b300ce0ef40cd800d15e2043446581390866059439184071d7211c42418631081a1bac6d084eb09ca0cac08d82910172173c30b85f10571043621d88b1063a2482006c43b013e003405b810986663bd436486c10d8e1b0c24287010e960b345d38c2702920fb41bc40b3800a306457d843b1a8600342978ee1016501460b28ebe801b1f144588d728007011400680610006014424e832d1afe088408a817b02d6279c0b383bd1986019c026810919190146028849d065a35fc08a817b03de05ac4f38167077a330c033804d021212746bf811502f605ac4f38167077a330c57980d986c62c62028c05101b1042e1b18b7080a312741968d7f022a05ec0b589e702ce0ef46618067009a0144084c7c903521de403d4051893a35fc08a817b02d6279c0b383bd1986014206cc005013e0364082ca93168d036608a849d065a05ec0a9800507523acc3c28c61025a197c35286670f2202f67708c36800710ec1cf8061022a1274006832d02f605ac0b38d7f13ce0134022800303de019c1de80bd0d521a9c0c981090ca2196423d8b7b06aa095c17b8291109613bc17940038876018408a849d001a0cb40bd816b1afe279c0018067077a02f4353847b069d000e022811500c21274006832d02f6054c00286bb013e2f0c0a1810b000600245aa83a91bd103163758c9b09ce325a028c31718850036030800d093a0454060845d00e6083c4ad810511d100360228005022a01340068051183206ac0e34051801a10ec1cf804500c201440a28d728167350c2978c4a80a310ec35d8115009a030405981ab00a2069c3da8acd1f662efa028c6bb01660ef421d80c1041e03640d3843b0c860144425896104c20b54332400d80c21aec022800d184a2b9c6098bb306c6348c611400d842201140028061001a0514482400d84221aec08a804d013e117408683bd001a387475186eb03a614440628ad905de2ebc3928b30818b0844062895d097a2eb2006c00d17ad02ce0028bc2801b10ec059800c821b2ca45678bc501f70ea436f40d5800a2ca44eb8bb9178a2eac09a8bc6808b028c0224095922e02543754045808a2c1205ec3bd009a04540bd816719861ca406e85e916f50116022809f01790256206840901131394275832b01f638b203cc00118810116582809f16ba01e4022407f988201fc616407998fa02540308079065a36b432f8c7680f3027c5ae8c1d00c2025403c87c5011203543648d671775035607e8c1c81133a8c030866f0786127477a86c90e12121463d810d19d218f42968d6880f3027c03c832d1b5a197c06a40798f8a027c60e814b00f22d7c595873502a604b459083f90d921b0435986e5024d01e660e80790111052e60e87c507fe011c096c04d072501e636086e50d921acc3e2807918ae2f0439a8153024d03de07e86c8812b018407b8ea3012a0cb46d6863d18fa043663d8c39096a39c204acc7d013e2d7460e843b00c21f14023845d01121b2436086c70e121c9c3668701047a08545108bc9078e123c6a182351ea61d941b68325012903de3e2809f01ee2d8c62e8bcd028637ba07bc38d19ca315203cc66f093a0ebc03c808902a61b0407b85c281ab320c62b8b5f075e0662030c0a300c102360028c6080c30434046800701aa01847bc89af133101860468af1011a2c44046800701aa00541998b0f00c22c5a086c08d15e2023446580d5960a023604f80d5011a04340038f7909460cc2086c0d5000e023400a810d169604460008c4a821b001c7bc84a30cb623343f48edf12460e0c6d18fa11385026608a804d021902360038015011a0262065c00518c62da464a81ab1c3a086c79f8c0481332da40008c94811b0354003808d0132032c0268115074a00146218c2f091606ac4ce8bec81330264065c3a517221e346214099802a2d2c6218c471896086c6a4815b17da018c5de408d81aa001c00a808d0132045402680051ef2032c0d58b55196231a2065c115009a010c00281110196041c5b38c6118061c940e98e1c819704540268fa304823cb40b1815f0b66368470e80cb1d89044608a804d000a292c5b78c69191e302c70e8e9103ce1b0479c8bd9021b3e8c796816302be3baa046c0d5000e005404680998132038c06fc00116cd02665d38fb1191d023606f8043021a276c0468363013104360218317020f0e94245899d06ad037e08a804d1f463cb439480de81e70d8c64c40df82e205cc10540d5813e02f4003400184360ed429b8381038a1b3c00040c782a63e8a05ecb5d002a011204cc3a701e2021440b86c109161b345ed8e1316e10236021887b010a1b040468363194102361b180f280ff1e6c5a440799cd6022201ac21719b9009e1bb8383137900766cb8ef4800f009c624801d013a001c00e802700fe00d4169839b010610ec77784a3137a1f2432f832d035210ac21489230d4a17a42e78079149a089c33d8de512d6242c4b2892f0c46) (q (ReplayFast.packedGroup 6 0x145409e401d8b42000a004c043010e1b2424284a30012012c5b640098086021c36286d90d821b34364870900e60074324821b0e4a394466f8c25147a290405f8f5303a60754004805b064a046413a808d0d6a09340a38ea70199007600e8c9a80c30014021808700c231a43248efa80c327944f18b3717ee01945fc404d98920194748404780ce013408a85830232381428a87bb06a500c61df80671aa21bac0188f590ef203b42ee402d8146027c0168af1005a2d2c023802d0221011e0168b4b005a005402380fb189100b60168b0f00c200b4031406180c2010c0238005005a00547518b571f6a31b2031c0df191d01860168317008d00b6016804700c2000c2d088ca80c300b402380610b8207bc58a8ab7162e14bc199821b03c62c441de80b30dd611c426d8ba880c300b402381ef00673a8c465402d8006018c2d08063008e010c199802d00c23a8c5b68b6f010e0e9c36486c11eca12140194061805a0184023402d80c6011c021802d00d2062c02781ed01323a8c0d5810102de05d41fd80ad05a602340a4874f07da034c476891b11ee0a542f0824f199e3a7a046cba513aa274c0468ba6815b04245be8245041e240a04cc047001a0882046c065010d01a602383a900c613ec001802d03ba02340338ea300d20cb404c8f250e9e36cc1f68489091612bc36286d90ec60fec05683bd122e066c3758409081a144c27584e51a9a1a8c33686730b9e0a4412c85f8815b32546498a3500c902667518b83174a19245d3406980863bd436086c50d9a1b6404c814907da02b41de8109018a30240348c24815b0fb40a48ef50d8a1b6436086cd0086266c2458c210296328c0348c0c813304245d2408d8752010c0028ef513361b2436086c50d8e122424584850e121e1436c87010b3602640a483ed029e02dc04680d101aa01440568e0281a310747cc8223196231d205bc3ed0292001477a86c50db21b04366804302962fdc0348c74811b02346124099800a2e045cd86491731018e0238063002a0cd404ac36319623262031c047066a018c0234069849a0342016c069008e000c002802d15fa025406c402d808e00140348003005a318404ac115009a019c04c402d80d200b4023809513b6049a04ac115012a00540858115009a300c1b180b7193d0256646809501970d8c6034069822a0134023800300d207bc03380cb0133046428a80988197011c03488ca81331bac1a983bd0f4a1eec2d780da80d3011c016800300d2168408a89db002a01340794069805a04540268047000603c42d4809904ba07b45bd84cb00d1026600185a900860454026810f023239740f386eb06a60ef430480cb0132041a087c005044202545fa40f18006011c2cd833500c7010c1b18fb5192d00b6001810f0b42011c4658047021e005408a804d01e6018c19a8363020a00b407881d306dd03ce0798363066a02dc603410f822a01340238003000a05440ac8c611d4606ac08c82110a2a147c64686eb12be0e841de810f00863bd47b286c9071e056c2fe410f821e2ae20adc4bd071e27b40328b3c82b3054408a804d0006056403381ab0232160c28a86eb06a60ef43dd8e0482b3011c0028c19044207bc0a5c14d0c863d440a5819682a3011c18b804702b20644465814d1a860dcc0a84127824e32320acc36318450546321815108961d6c3658f5111950546465814b867a39c20a2ce0907ba036a023c0a3008d04f61de86ea8273005410b821516c904660268118808f011c61c40658d92019436040e18efa2faa023c003008e03842d0821881c32c14001804701bb166c2d0807b9dea1b0436686c90f0a1c240c78c7c808f027c582804718fe32c45ae4047802a31f40238ae91e420cfa023c1391386018c08a83bf00ce013c00a8d510dd601ec0e98ef50d921c2411b832318ee011c12e8b7b01c2037432c85e9093a00c2023cc1d008e3bd436387010d92121463e8379067a37ea09cc015138604e45748869067d04e608a804d077e019c3b68d5100f61bac0f98e0f056a0aa409c849d01c104e6018815101b904b677a86c90e123d12093cb6701f62c3a087cae3163626c409a40bd800a043a04acef50d8a100436486f7009a396c1f381f8803b12f400e408999ca30b2001c0a3000501860028b54808b0014617400380c2000c0228f79017a025410f80bd00060054022808900c1025603383bd0336127404a408980ce0ef40cd849d1ef2027c375834f081a102404481cb022f0004082c0f3189502f6022800515f601140018005002a027c05e8001020902de10d8e9119e61b040e986cd00f6015c66f408d800a306c4f889e0800701140308003011a28ac6248221093a019c1de819b191a109c1b18471192e245c1a8840d081202da046c061008a000c0468af1013e2c3c21381ef077a11c455b80b383de019c1de819b135226ac1b18b13122e3a8c1a8840d162e13ac6d08135023631cc70e408d808a0184001808d01660ce205bc4eb09ca02da059c3a9013e00ea046c09f06c63bd43648485011a109c05983bd08e203ec1de8067093a027c4e28b6b122e3a8c1a8840d16de13ac0f440b7865602e46ce8f40816700146ad86df1525023618b808d1d462d9c09e8c8e80070114030800318922c54002809f032213ec6338b6d077a32c4062400380c212740228003065a) (ReplayFast.packedGroup 6 0xf2c00a897f154a2a1c530821b00220fec53383ed0b42048a008c3650796005435d8e1b0021018e031801b86ca006a01dc5370075018e1e6836500c632c45304063874e010c3dc8f8e80c3109c466405186660f2c7848eb502620744552404f885a0bc2018c3bd006100461e58eb514e629fc1d38010809b10b41a185c680970f0c20484e71af1011e15b86a88067131424b84270786354c01984948077108475b4033873601f413f8541092e32dc204818c8063341c1a7402d8d921e140368e24804f1274028401d800a2a5200dc3cb002a2ab2008c41d0a6e080435980110e3500362cd80068013019473b4003813e0034004802d0146006c00e8005000602645764003809e000c0ee8ea303560134113811302ee05d479880470c0e144c013401d814600345778b4900f200345a480a315de006c00a8ea30112312200dc01b001a028c578401b803a00b400184a3001a002401885a90732006c32d8a4d0f5e045c5a18b27028229bc2014031803a003400a8c49004b2d2c1d4803a803b028c0068aef169201e400e800d169200b42518031001a005462480a315de307407e86df0d920ecc6b38c3d0f8a2eea00ec00d003a2d2461683af187e01fc62082cf0da900760068b49185a0ebc0518aef002a1b7c624400d801a0024027802d0006077400e80250066012c0d5811302ee05d402386070a2613ac013c0270235012e05181ee8067000c02680a3176d009600e800d0146232a00ec00d0825006e00a801c801b027c02183330012013c0c5802d00060774039801b001a089c0128033009606ac798811302ee05d402386070a26046c013804d83da013c0d581770226011c287811901460aac0da820f0732156c696845500c2115a025c00516b60e9c1c084b10a6e021c10b87070e961e042bd86c90d8208cc7a98f190d661c6439080e91d4900ce012833500350096006822700360024027802d0146000c0ee802503da00cc0d58f310232044c0bb8175008e181c289850f0236012c013c65f004e1f2435189170ce63402025c2ab036a1684107404780ce1bac1a985af1b5100ce27d818b042a00140218073010e1b2436087090d9a08cc11a8f531db63bcc182805d00b6078437c8a13141e1c52012c00d012a006a00ec3990cb6128c0ee820510120cb44de82fd1bca10ac214856d0d46180c793400d8036001400a801d066a3a8c0068b58803b006c00a8043003a3a8c7da8220803b010c00a83630ae200741df8fb50189007607d8bb48037010c004802d00060074113802516ca085c01985a10006010c1138b65042e00cc5498f31003500ce2d484a30cb60e643d78b2b0162307410289db1b6223ea012c01d044e00240168003004a00cc79885a10037013c0d5817502ee05bc0f6811900ce028c00181dd0036009c3e4819b122e046c680842708e1006e10782ab036a006c061851912721e8468186a28067019c00181dd0b52196c1cc8139006630741028027137a066c1334033800616a432d839909461ebc0218cb101622f3a012c01d014632c4012401d802a0074751803316c62d8469b8e3e806700b400a801d1d46128c01980318f920cb432f80308067307463e80f71de900765ae8cc518a90026051801d001200cc56d809f0146267c4d18aef06822ac41d48215008e2bd47518af70a6e3d3c3b08071054204844bb86ff19d6070c186805b03a6075c37a87050e2a1c5c08c82350e561dcc5628501032a3a82023cab1042a05fc0ed826d0df6312400a8af68067027c004801d0066012c0238b3507122d4a023c00900060074019804b149a011c2d0800117e23524629404780060074004802d014600cc02585a91892083403d8046809700547518c490a6a03ec5a8830f166900ce004801d00062fac4fb89fb00962d247518c410b420132004c01d005a028c04f800915c2000c051809f00c600cc034808d157e217c2d08abc811b000c04f80a300c600cc03485a1014628c458a40698b52128c32d83990f5e032c2e0806906c62aea034c33306c62c744db89b315ae37641158419137a2baa031cadf156a05fc5188b0b002a2c346dd86ff0dea335c2d08b088013000c03485a1001101861c18d01122d0026034806100c6010c00e802d0146000c10680870d921214359807b001202341808b41166634ac07c82d91d4902360218cb11f6a303a03dc4a3004e1f24196865f122e1bac1ed82fd05fe144c27285f71a161a8a034c06100c6032c02180870d921acc7a7810480c3018c00e8ea301963a8c00a80610321018e04f801d0006018c03d85a100d22ce46588c0080d305fc0348cb11e9e1b745b0406996ca321c0ed812c80c7010c1a080151d46018c5ff84bb1539018e0308c85011a352200ec0a3003a01a400e809f00c6001404ccb4707521b7c0008c49002a30da031cb49185a0d2c5f5401d813e007403180a3000602642d0800515662b745188b02813300740518ab515be2be402f8a31075e2c2c00a80351619007604f801c80c3010c4c0401d80c6000c04c859b003a018204cc06301ba000a046c21516c5018e05189c3013e018c05e8aee80d3067c577406380960014095404b9692038461f40478146011c5bf80870d921e1402583bd0dd6136c0998c4a80971b0436686c90f0a12141d48c4b137e34ac3c88e5108da04ba023c119008e)))) (q (q (ReplayFast.packedGroup 6 0x27e36086cd01190266011859d00d2003404780c519ca12fc6304069801a02f401180a709360d6c04f8afa8047003405e835b0076139c047876d0131003600680691741003601180bd00d2030c00680cb0e9e12d464840cb86ce3272006c0bd018601a400683bb00e6032c1f6874f023a12bc5198a371dc630142738a9b1d963b0c0de86711a8d032e03480231911030e034800d014e2c42034c183017a008c006819d04a500360338023017a01641b3800d00d1008e01180bd01860d9c250818319220e5435e40c3817a008c053836700e62c4c1dd808f0b3a26ea011c0bd06b6019c1d980590076008c061807508423322061c93909be054c15d8e66817b00ac547802b018602f46628a94818702f405d80c3151e2aac77a86c9090a060c55380c9811e38fc55480c5893601ba061c0a9017502fe77a86c9090a1b7c71f83b3192102f605d80a9014e295a05dc003006102e624d8ca8816f16942528e94816710b405a85c71c2101a650d8068812714d410a80928133166c33780990fb902b63de861481571e2405c407f80de005e3c7801709ce0eec0bb8136809f12841ca804f058a01fa051c76d09ce167454d8cd50a4100761ca801c80df167435e837d00dd027e6ed86bc813716741dd84e7069a16247658dec80df0eec273806f0f1d026668f8390812b19e41be837b06fe0eec15f83d103f62b0a027c3950776013a049c3b308422dd43fb4091872a36543258492811b16fc1be859f093219bc306809111dd01fe216808107ea3a2a026c04d0d9d01f6250839507ad01ee00a800c8037006c70c40659e760052022c599002900d618186ce805b0ed401a402b8152000a00dc3970029006600c801b014e004200dcb0f0033006404680a7003600a470d802b1b821b3c37e8f4f006500ae051807b00fa266200dc0a31e1200a41da802b00b2370413b86cf00661ddc3e180791b8a006c19d402b876a028c016807f00ca0ccc049802b0f8601e411581f10089024e19983b50a5e0e6c09283e709463a3a044c0a90111023600c800b015202241db85768113295c578835b15f500160028ae880ff00144c1407d800a261203dc005131101e60028c1c80eb00145e44071800a288a036c005091d01ae0028c7c80d300146404067800a31e2032c0051519018e0028c3880c300145ce4057800a31fa029c005143901460028a20808b00145384041800a31ea01dc00518a900ce0028bfa8063001454f402d800a261a015c00514f900a60028b5c80330064012c0a700322c4c0548af106ce295a00cc019001500761de842704e100460028c7680172c14002c0050796000a002c011000a2a3a003c21500163342002c1e5000a001a00dc2d90451001600e801b0a8e0f2c006809d004a062c0024025813a007401681d9004a0e940e68032804b0f2c098401d800e0094014809d003a006c2a3803109ce00aa018c05300fa109c1de839b04e2089c7988497098a354c69685ef0532151423885c90b96139426184ab01920a441fe81bd199500960088c43004a0ea402c809d0022006c0208f7d00623322012c09d0065001627d8011000a006c526803300b20ea477986cf0daa00946254029813a00b40ec8029006700445a540258eee1bf43c28024805b00445f6402599a208a42ed82e9138e06040164007802201140088af1003600440038024805f01d41194007800e0044017402d894e3c72003c01115e2006c29783a700d60f042a383cb0072355c7b28d450d9200b4244863d0f0a084c7c78f830136136c2ba866717e6001a017cf331895006e002802f00362a52017c01b003b0f2c77c401b80360044547401b8022006c00e8e1b189100761e580ab002231241e580150022312c00883a71f1e2bc426d80390961006e0088c4900220f2c00a8c4b1f022fb2008c94f0796006c008800d07963a6c00d84e700760074017808f005700cc39a828303ba347c657401d803a00ac017403b86ca2a941b1801b005e00741d483cb1d3624943c780570e2633247948031887a0d12015c1ff0799006e1b2801b1559008e011802a803700ec00d8031005e00741b2898b026a29fc3e181f08077006c018802f003a0d9401d4031806200441b2857100a100ee1d38333131604d40304031803a0d9400d803b07361314696863d0bde00bc00280630d763c2c011803112fa2862031c02f003600ec26283e7003a14bc0928365074e0ccc030ca731316263c53f87c304562a1a01dc02f00762f4415d81650866086c00e83cb1d360ef405d804d8dfa1ea201dc02f043600742978365074e0ccc1e58e9b154a29cc1de841d1cf238ac36784db08e63bca017c0110796024a00ec0111e09006e1b28a57196200441e5802e802300441b2801c8023006c03180110076013403183a7002200ec03287c306ca0ccc03080670a6e085c1d38333084237643a38a5b0dae3832032c063002200ec3e1836514fe0e9c03687608077018c0088e1b074e0d94199806500c200ec21688cc8077085c03384210076376453c406794b229a410b8dd900e211b4150406180223de4030836513220d8c4cc8aae80230d94552801101c63a02032c09d00c500461b28aa50022018c1b882091a66380c00b8e1b013a189c1de8365079600541fd8a6714e629841f6813f04360d4448483151ead0046031809d06ca) (q (ReplayFast.packedGroup 6 0xe54213801d0eba385c1e7863d0082355464d4025809200bc01b849b009e009464d89b500950096024802f00122e9c35d8bd900723e4c36387010d921bdc242841d028629245258a47148a00dc22e808f06ce32640128c2700aa302c25e86bf00dd015607583b9065a169c05c837b08e206f411381f4804b190c012844b07d20cf41f5854f0a6614c42d8806c809f0d6c6344049800202a401b4045801a312a017c001005d00f61da8537007900be017800d192a0ecc020c215048d005e01f81491bed0026004801700b200fc4d04009806e005c02c803f008a003400489a1191d002600b8db30d821b340a48041001a151c02280c107f6002402783ed0b4e2482020c045008232340248c61076e02da024ccc51885010600b8db30d821b340248057008210cc0b283b90936120c00b8db30d821b3404080b904e63c4404084330772120c139805480af005c6d986c10d9a015c0068f3680af005c6d986c10d9a2cba024c397001a3c42020c049070a011400b8059007e003400483331d5a08fc36486c10d8a1b1c38486cd0dca1b643808dc1008229246478bd908ba0fb40578d29088e033c355815702aa01b408181c10e3900260068c490012312a024c01700b2012436086cd00ae003466f804080af012436086cd002e126c1dc806500ab3a5c027cdc11896012e1b38c9880930e140228db31d5a310a022c04509420e5400b803f0182003402487af1d1617bc04386c10d9a012c0a98c291271012e6ae8669076a3252024c00d008a005c02c803f13420102022c045002e016401f80c1009200344d08bd880930ee425080911d71011601f813b010a005c36086cd00923c5c0224049802e1b3408f8dc109420e5435e801700820ee42bb40459b82003464c4041992a32f45ec4017817602a400b8a8e807705243994037801a015a004ca0313fe0022017c00d1559005e658801700ae02a45564025829a1c42009c029000b001404e800a800b00142a380118432018a007c0390762106c6ff808700261ab2002c06300d6015c0018031000a019c00783b100860ccc0438dff0d92108435980750a123a92007c0630666015c035800500ce0ec400180310022106c6ff400580c6010c02b8169000a12dc40480790f42085c0588024800b015c001803102d200140208361125200ea002c063071200cc02180870d921acc75282bb000a2f4403a400580c6010c04386c90d6633640be800f0d8a1b641c08707042e132400887b3028601e41028acb000a018401780ce804b27a403a400d802e003403180a715e2023c01b805f188e02a478b8a8e802f012c03880170936019401b804b00e20034054808f1556017c04c4017806e012c038800d015201cc03d8017004a0114021804906ce2a9c5398349154901265548c9117aa035c645404580aa0d9c02a800d006e012c0388073002e00941cb80a9131a01140278a7f1d2212e4364833f0dee01940bb804880ab003401b804b00e201cc00b8025072e02a45548a39008a26e46034025801a00dc025807100e6005c01240458102006c21a8437016a0efc022853b1d9e01540c38f27107615942f88d74802f005c4da407b806e0efc0398045009601f40384073806e012c038800d0152023c555807f013101c600a806a809700dc03880a9009601cc02180870d821b343648485019201640464073811e003401b804b00e2017c05f40718096000c2a380831f39012e01b800d011e012c05380a914ae0d9c589805f818a01fa025c037000600c41b3804109ce264c038807b093a166c3ee866f1b7e012c0b886130325013e7038aa903b629fa01bc08900e600dc61780a907de2a3a01bc08900e600dc027809518ce2a540228397042a091c1d980b918c500de0448043066600dc039800d009e02545088bc3152a3bd410a809306ce1b040fe80b118c631943668bf51832126c2ce8edd01d61ef40a985c306b20cb43ee842f039e0432027c0a900e500de0068089006e1aec63183b3185e010c04382150d82091c3668a95018e025a01bc00d00e6017c0278089016a02041dd8095189214ec1cb827107a600dc01c8145022a2a3a04accc50111013e250839501ea013c0598a4281130224039405f801a1aec02f80950306318a04ac3af0dbe017e0068073014e26bc4d5804f161e2bec02f86bb14362c42044c0a70111013e1dd804e80e7018c0018e9a80df04740ec8048807b0ccc6dc400d801a00541dd80b6803f0fb400f8ebc804702a452b401f89120192006c00d1892008c00680bd003e355c3648709007a311c0ef8f44807b018c24d808f19ca01bc617401f801a007c0314023801a31141d980230dbe2bc2011c0a700c5003604f800d174a008c01e800d017a01cc0538b15147e167424d82eb07763bdc03e80b90eda139c6e68c8d06fa0254765858908121d3c33a84af015a028a01ec03d013f003405e809986ce325a01ec00d174a008c2ce83bb001a0ccc05e8073014e00f451f8c93148601a46468db30e9e106c36084af1dee39bc273878f153614b47cb40698b3a0eec03e403d801a2c52011c06b001b02f40068023007a01a424d808f06b601bc5cb406986ce2e8a01ec0610047003405e802300d200f402c809f010d008e01180bd00d20d9c0538b1280d3008c05e83670081008e00680bd00b201a401180991b66) (ReplayFast.packedGroup 5 0xcc017800f0012000602d8019000a0004008849b077202a474b804d004500660028017802202a41b3801c8003005c3e28001000a014c01986bb00b20144018802f005200940a48d84800300140298033000e005c0028029000200143e2802e8003010c0088059000a14bc4f580a90b4e00040a48d3d0c7a00b400883b909363ae435d8027065a011a000c0110772126c75c86bb023e001422e8001004e0cb415b8f6f0d51005e002804100c2001401480050022005c053803300a2355c3648485007201640a18367004a006401ac35b006d0066002801900260044053803300b2017c0178e4313d600d402a802c802f016420e800508ba018403280af00a600cc6ab86e90efe1b1418486d900523eac00b803d0de201b2032c0050061018600880a900b9016600880a900b20176002801c80b3016402dc0050051016600883b900b200142bb804c80b3001400140578066014e0538010807b039c01e4051800e00160508004809f02a400e404d86ce0092025c0a700190126252859d07761af4273876d1d960df40554045877626ea00ac003006600a43a7803080230034002c005002a0042000c001075901060008b2c807b00040ae403780022d5201ac001167500ce0008ab680630004591402f80022dba016c001168900a60008b4a804b00045b540238002298a00ec00114c1006600089c8802700044e24005800a003600080288017000400a8012801300045b4400780022db2001cb670003001c0018001011e006401b4007814e000c000808f0032003458b4003800e029c00140078006007424d83b900022bc4003800d162e2c54297800b14ae03fc0048419083a199c1528ad2803b00045888007001a2c5c58a8af10836002c07f8a56801702a40014007801a00040038b1100162c4c00185a3072e02e2005c00115e2000400183670045001e00180010152295c57880071b821b5c01e400780022c5a001c0030002002a001c037000e0ed40168025003a00940018067033a00c2016c02d000e00dc001806b00ea00c43138dc1006a01e2016c003006e0ed403a8031083a01646644007800e00960358003004a01640184025806e337c36786fd1c3636ec0194007800e01e400180371a621dd43668dc10061001e003806b1c36000c01b83b500c200c4019806300b20ccc03b4007806e0ed4012805100a61d8401687b101ca001c0d782a10a02017402d830d03ae3782012c033011e00341138037043610ec101806107f6018c1f68946803b085421985391c66054c15d804d012d002602c80ee800300040068049155a01140278049005e00dc0048a47174e292c0948025191e))) (q (ReplayFast.packedGroup 3 0xa402e800500960d9c012800d000616740224005802200a4009800d00ba00141b3802500be00d2009c001002600a401b800d06b6013a009c01d0012106c01880290046004c00a80070096007c019401580620064014800d004e017475180a5004a12d400a402788360fb4006804b006600ec026863d0091008e00c8003001200c40258033007e0524014808b005d007600180198052006402b8007003a0044000805d005e002400680430a5e351431e8d570d820ccc1d887190832385a00ec01d00d2003200ec011009a017200cc01100ba0d6c008805d001a128401b89b500990046054800c801f000c002c05d0096) (q (ReplayFast.packedGroup 2 0xc03182190001000e0508001801a02a402e802906b6000c01280370002001429d800d01361e3c010801a800b001400680a9001d001600180370002003425089b50049000e00b8028800300ac02e8005000e00a402580330666000c0098d570d921b043598011005e00042978009109e01047cf88aa8023) (ReplayFast.packedGroup 0 0x4001800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22470 : (runProg 6 (evenMask 217) (s22470,get4 s22470 0) p22470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4175 u56 56) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z6542 u44 44) u98 98) u108 108),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7544,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4486,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1383 91),Z6800,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,Z7804,Z2431,Z2431⟩,(R u128 Z3293 128)⟩,⟨⟨Z565,(R (R Z5091 u22 22) u78 78),Z565,Z565⟩,⟨(R u27 Z1554 27),Z7005,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2651,Z3524⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5995,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1894 101),Z7206,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2839,Z3820⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4228,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R (R Z6603 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u37 Z2291 37),(R (R Z7713 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4596,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1402 27),Z6858,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u80 Z2476 80),Z7844,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u128 Z3312 128)⟩,⟨⟨Z621,(R (R Z5161 u56 56) u78 78),Z621,Z621⟩,⟨Z1603,Z7045,Z1603,Z1603⟩,(R Z2694 u100 100),Z3595⟩,⟨⟨Z918,(R Z6062 u98 98),Z918,Z918⟩,⟨Z1958,(R (R Z7273 u44 44) u108 108),Z1958,Z1958⟩,(R u128 Z2896 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4336 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6643 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R Z7746 u98 98),Z2342,Z2342⟩,Z3176⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨Z1470,Z6901,Z1470,Z1470⟩,Z2568,Z3372⟩,⟨⟨Z679,(R Z5404 u56 56),Z679,Z679⟩,⟨Z1765,Z7093,Z1765,Z1765⟩,(R u101 Z2738 101),Z3663⟩,⟨⟨(R u27 Z938 27),Z6138,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1997 101),Z7362,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2938 121),Z4072⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4394,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z6741 u44 44) u108 108),Z1353,Z1353⟩,⟨Z2385,(R (R Z7776 u44 44) u108 108),Z2385,Z2385⟩,Z3201⟩,⟨⟨(R Z510 u78 78),Z4708,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1512,(R (R Z6952 u44 44) u108 108),Z1512,Z1512⟩,Z2618,Z3437⟩,⟨⟨(R u80 Z752 80),(R (R Z5504 u22 22) u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u36 Z1828 36),Z7148,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2798,Z3757⟩,⟨⟨Z1013,(R Z6362 u98 98),Z1013,Z1013⟩,⟨(R u121 Z2106 121),Z7393,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2955 57),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4182 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1141,(R Z6554 u98 98),Z1141,Z1141⟩,⟨Z2207,(R (R Z7549 u44 44) u108 108),Z2207,Z2207⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4520,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),Z6835,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R (R Z7818 u44 44) u108 108),Z2435,Z2435⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z589 u44 44),(R Z5106 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1565 27),Z7012,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2662,Z3550⟩,⟨⟨(R u65 Z872 65),Z6000,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1898 101),Z7242,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2853,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z6614,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),Z7720,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4612,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1422 91),(R (R Z6865 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),(R u128 Z3316 128)⟩,⟨⟨(R Z640 u5 5),(R (R Z5179 u56 56) u78 78),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u80 Z1635 80),Z7059,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2698 u100 100),Z3613⟩,⟨⟨Z924,(R (R Z6073 u44 44) u108 108),Z924,Z924⟩,⟨(R u37 Z1962 37),Z7280,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2908 u88 88),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4352 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6647 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R (R (R Z7751 u44 44) u98 98) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3182 u64 64)⟩,⟨⟨Z475,Z4664,Z475,Z475⟩,⟨(R Z1494 u85 85),Z6911,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2580,Z3378⟩,⟨⟨Z689,(R Z5426 u22 22),Z689,Z689⟩,⟨Z1791,(R Z7129 u98 98),Z1791,Z1791⟩,Z2758,Z3689⟩,⟨⟨(R u91 Z967 91),(R (R Z6144 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2009,(R (R Z7370 u44 44) u108 108),Z2009,Z2009⟩,(R u121 Z2942 121),Z4094⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4414,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,Z6765,Z1357,Z1357⟩,⟨Z2392,(R (R Z7780 u44 44) u108 108),Z2392,Z2392⟩,(R Z3234 u64 64)⟩,⟨⟨(R u27 Z520 27),(R (R Z4962 u22 22) u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1522 u22 22),Z6986,(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2627,Z3446⟩,⟨⟨(R u80 Z759 80),(R Z5568 u56 56),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u36 Z1837 36),(R (R Z7153 u44 44) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2802,Z3763⟩,⟨⟨Z1029,(R (R Z6373 u44 44) u108 108),Z1029,Z1029⟩,⟨Z2122,(R Z7522 u98 98),Z2122,Z2122⟩,(R u121 Z2975 121),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4196 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1147 u88 88),(R (R Z6574 u44 44) u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2219 u108 108),(R Z7688 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4532,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),(R Z6844 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7823 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R u128 Z3302 128)⟩,⟨⟨Z593,(R (R Z5123 u56 56) u78 78),Z593,Z593⟩,⟨(R u91 Z1584 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2677,Z3569⟩,⟨⟨(R Z904 u22 22),Z6012,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1903 101),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2857,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z6632 u44 44) u108 108),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2316 101),(R Z7735 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z417 1),Z4622,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1427 91),(R Z6891 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2547,Z3322⟩,⟨⟨(R Z665 u78 78),(R Z5294 u56 56),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1659,Z7065,Z1659,Z1659⟩,(R u37 Z2706 37),Z3618⟩,⟨⟨Z929,Z6077,Z929,Z929⟩,⟨(R u37 Z1972 37),(R Z7343 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2929 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4360 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,Z6702,Z1330,Z1330⟩,⟨Z2376,(R Z7761 u98 98),Z2376,Z2376⟩,(R u128 Z3188 128)⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨(R Z1499 u85 85),Z6924,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2589,Z3385⟩,⟨⟨(R Z695 u16 16),(R (R Z5439 u22 22) u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1814 u100 100),(R Z7133 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3708⟩,⟨⟨Z985,Z6202,Z985,Z985⟩,⟨(R u72 Z2052 72),(R (R Z7377 u44 44) u108 108),(R u72 Z2052 72),(R u72 Z2052 72)⟩,Z2946,Z4112⟩⟩,⟨⟨⟨Z139,Z4436,Z139,Z139⟩,⟨(R u27 Z1371 27),Z6771,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2404,Z7787,Z2404,Z2404⟩,(R u128 Z3246 128)⟩,⟨⟨(R u91 Z544 91),(R Z5066 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1533,(R (R (R Z6994 u44 44) u98 98) u108 108),Z1533,Z1533⟩,Z2639,Z3467⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5857 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1883 37),Z7159,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2806,Z3786⟩,⟨⟨(R Z1036 u88 88),Z6497,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2140 u44 44),(R Z7529 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2979 121),(R Z4160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4212,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1155 24),Z6590,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2276,(R (R Z7698 u44 44) u108 108),Z2276,Z2276⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z334 72),Z4548,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1398 27),Z6851,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u128 Z2469 128),(R (R Z7828 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u128 Z3307 128)⟩,⟨⟨Z605,(R Z5136 u78 78),Z605,Z605⟩,⟨(R u91 Z1592 91),Z7023,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2684,Z3577⟩,⟨⟨Z910,Z6022,Z910,Z910⟩,⟨(R u101 Z1939 101),Z7262,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2888,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4322 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R (R Z6638 u44 44) u108 108),Z1254,Z1254⟩,⟨Z2325,(R (R (R Z7741 u44 44) u98 98) u108 108),Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),(R Z4636 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,Z6895,Z1446,Z1446⟩,Z2557,Z3341⟩,⟨⟨Z670,Z5341,Z670,Z670⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7087,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 (R u21 Z2719 21) 37),Z3635⟩,⟨⟨Z933,Z6094,Z933,Z933⟩,⟨(R u101 Z1986 101),(R Z7353 u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2933 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1346,Z6732,Z1346,Z1346⟩,⟨(R Z2380 u78 78),Z7771,(R Z2380 u78 78),(R Z2380 u78 78)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z506 u78 78),Z4692,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1504,Z6929,Z1504,Z1504⟩,(R Z2593 u98 98),Z3415⟩,⟨⟨Z739,(R (R Z5484 u22 22) u56 56),Z739,Z739⟩,⟨(R u36 Z1821 36),Z7142,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2792,Z3746⟩,⟨⟨(R u24 Z1001 24),Z6262,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u57 Z2067 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4464,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1379 91),Z6795,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R Z7798 u44 44) u108 108),Z2424,Z2424⟩,Z3257⟩,⟨⟨(R u91 Z555 91),(R (R Z5084 u56 56) u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1547 u78 78),Z7001,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2646,Z3508⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5974,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1890 101),Z7180,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2829 u56 56),Z3813⟩,⟨⟨(R Z1041 u88 88),(R Z6538 u98 98),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7537,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2998,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4176 u56 56) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1138,(R (R (R Z6543 u44 44) u98 98) u108 108),Z1138,Z1138⟩,⟨Z2170,(R (R Z7546 u44 44) u108 108),Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z247,Z4488,Z247,Z247⟩,⟨(R u91 Z1384 91),Z6801,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,Z7805,Z2432,Z2432⟩,(R u128 Z3294 128)⟩,⟨⟨Z579,(R (R Z5093 u22 22) u78 78),Z579,Z579⟩,⟨(R u27 Z1558 27),Z7006,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u36 Z2655 36),Z3525⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5997,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1895 101),(R (R Z7208 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2840,Z3823⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1194,(R (R Z6604 u44 44) u108 108),Z1194,Z1194⟩,⟨(R u37 Z2294 37),(R (R Z7714 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4600,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1403 27),Z6859,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7846,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 Z3313 128)⟩,⟨⟨Z624,(R Z5165 u78 78),Z624,Z624⟩,⟨Z1606,(R (R Z7046 u44 44) u108 108),Z1606,Z1606⟩,Z2695,Z3598⟩,⟨⟨Z920,(R Z6063 u98 98),Z920,Z920⟩,⟨(R u37 Z1959 37),(R (R Z7274 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2897,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4338 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6644 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R (R (R Z7748 u44 44) u98 98) u108 108),Z2345,Z2345⟩,Z3178⟩,⟨⟨Z462,Z4656,Z462,Z462⟩,⟨Z1476,Z6906,Z1476,Z1476⟩,Z2571,Z3373⟩,⟨⟨Z680,(R Z5412 u56 56),Z680,Z680⟩,⟨(R u36 Z1771 36),(R Z7118 u98 98),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u101 Z2740 101),Z3665⟩,⟨⟨(R u27 Z945 27),(R (R Z6141 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1998 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121),Z4074⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4396,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,Z6744,Z1354,Z1354⟩,⟨Z2386,(R (R Z7777 u44 44) u108 108),Z2386,Z2386⟩,Z3204⟩,⟨⟨(R Z511 u78 78),(R Z4712 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1513,Z6953,Z1513,Z1513⟩,Z2621,Z3439⟩,⟨⟨(R u80 Z753 80),(R (R Z5505 u22 22) u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u36 Z1830 36),Z7149,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2799,Z3758⟩,⟨⟨Z1018,Z6365,Z1018,Z1018⟩,⟨(R u121 Z2109 121),Z7395,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2956 57),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4184 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z6562 u98 98),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2211,(R (R Z7550 u44 44) u108 108),Z2211,Z2211⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4524,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R Z6839 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,(R (R Z7819 u44 44) u108 108),Z2437,Z2437⟩,(R u128 Z3299 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5111 u56 56) u78 78),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1566 27),Z7013,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u36 Z2663 36),Z3551⟩,⟨⟨Z883,(R (R Z6001 u44 44) u108 108),Z883,Z883⟩,⟨(R u101 Z1899 101),Z7245,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2854,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u88 88),Z6618,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2310 101),Z7721,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4614,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1423 91),(R (R Z6866 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2532 121),Z3317⟩,⟨⟨(R Z642 u5 5),(R (R Z5187 u56 56) u78 78),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7060,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R Z2699 u100 100),Z3614⟩,⟨⟨Z925,(R (R Z6074 u44 44) u108 108),Z925,Z925⟩,⟨(R u37 Z1969 37),Z7311,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2915 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4354 u22 22) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,(R (R Z6648 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3184 u64 64)⟩,⟨⟨Z478,Z4666,Z478,Z478⟩,⟨(R Z1495 u85 85),Z6921,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2582,Z3380⟩,⟨⟨Z690,(R (R Z5427 u22 22) u56 56),Z690,Z690⟩,⟨Z1811,(R (R (R Z7130 u44 44) u98 98) u108 108),Z1811,Z1811⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3690⟩,⟨⟨(R u91 Z971 91),Z6154,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2011,Z7371,Z2011,Z2011⟩,(R u121 Z2943 121),Z4096⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,Z6768,Z1358,Z1358⟩,⟨Z2394,Z7782,Z2394,Z2394⟩,(R u128 Z3239 128)⟩,⟨⟨(R u27 Z522 27),(R Z4975 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1525 u22 22),Z6988,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2630,Z3447⟩,⟨⟨(R u80 Z760 80),(R Z5582 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1879 37),(R (R Z7154 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2803,Z3764⟩,⟨⟨Z1030,(R (R Z6375 u44 44) u108 108),Z1030,Z1030⟩,⟨Z2134,(R Z7523 u98 98),Z2134,Z2134⟩,(R u121 Z2976 121),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4198,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,(R (R Z6575 u44 44) u108 108),Z1148,Z1148⟩,⟨(R Z2220 u108 108),(R (R (R Z7690 u44 44) u98 98) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u128 Z3089 128)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4536,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),Z6848,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2463,(R (R Z7824 u44 44) u108 108),Z2463,Z2463⟩,(R u128 Z3303 128)⟩,⟨⟨(R u80 Z596 80),(R Z5124 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1586 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2678,Z3570⟩,⟨⟨(R Z906 u22 22),Z6014,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1904 101),(R Z7253 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2858,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4300 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z6634 u44 44) u108 108),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2317 101),(R Z7736 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4624,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),Z6892,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2548,Z3326⟩,⟨⟨(R Z666 u78 78),(R (R Z5323 u22 22) u56 56),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7084,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2708 37),Z3619⟩,⟨⟨Z930,Z6085,Z930,Z930⟩,⟨(R u37 Z1973 37),(R (R Z7346 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2930 121),(R Z3903 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1331,Z6704,Z1331,Z1331⟩,⟨(R Z2377 u78 78),(R Z7764 u98 98),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3192⟩,⟨⟨Z485,(R Z4680 u56 56),Z485,Z485⟩,⟨Z1500,(R (R Z6925 u44 44) u108 108),Z1500,Z1500⟩,(R Z2590 u98 98),Z3386⟩,⟨⟨Z724,(R Z5443 u22 22),Z724,Z724⟩,⟨(R Z1815 u100 100),(R Z7135 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2784,Z3713⟩,⟨⟨Z989,(R (R Z6205 u44 44) u108 108),Z989,Z989⟩,⟨(R u72 Z2053 72),(R (R Z7378 u44 44) u108 108),(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u57 Z2947 57),Z4116⟩⟩,⟨⟨⟨Z141,Z4444,Z141,Z141⟩,⟨(R u27 Z1372 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2406,Z7791,Z2406,Z2406⟩,(R u128 Z3247 128)⟩,⟨⟨(R u91 Z548 91),(R (R Z5069 u56 56) u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1537,(R Z6995 u98 98),Z1537,Z1537⟩,Z2641,Z3489⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5927 u44 44) u108 108),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 Z1885 37),Z7168,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2825,Z3789⟩,⟨⟨(R Z1037 u88 88),Z6518,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2141 u44 44),Z7531,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2980 121),(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),Z6594,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2278 37),Z7703,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨Z352,Z4552,Z352,Z352⟩,⟨(R u27 Z1399 27),Z6852,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u80 Z2470 80),(R (R Z7830 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u128 Z3308 128)⟩,⟨⟨(R u80 Z608 80),(R Z5139 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1596 91),Z7025,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2686,Z3578⟩,⟨⟨Z911,Z6030,Z911,Z911⟩,⟨(R u101 Z1940 101),Z7263,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 Z2890 128),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4326 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6640 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R Z7742 u98 98),Z2329,Z2329⟩,Z3155⟩,⟨⟨(R u65 Z447 65),Z4640,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6897,Z1447,Z1447⟩,Z2558,Z3351⟩,⟨⟨Z676,(R Z5348 u56 56),Z676,Z676⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7088 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2729 101),Z3641⟩,⟨⟨Z934,Z6114,Z934,Z934⟩,⟨(R u101 Z1987 101),(R Z7354 u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2934 121),Z4058⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4374,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,Z6734,Z1347,Z1347⟩,⟨(R Z2381 u78 78),Z7772,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z507 u78 78),(R Z4696 u56 56),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(R Z6949 u98 98),Z1506,Z1506⟩,Z2594,Z3417⟩,⟨⟨(R Z747 u16 16),(R (R Z5490 u22 22) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u36 Z1822 36),Z7143,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2794,Z3749⟩,⟨⟨(R u24 Z1002 24),(R (R Z6265 u44 44) u108 108),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2093 121),Z7384,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57),(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4470,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1380 91),Z6797,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R (R Z7799 u44 44) u108 108),Z2427,Z2427⟩,Z3263⟩,⟨⟨(R u91 Z557 91),(R (R Z5088 u22 22) u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1549 u78 78),(R (R Z7002 u44 44) u108 108),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2647,Z3517⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5990 u98 98),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u101 Z1891 101),(R (R Z7181 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2830 u56 56),Z3816⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z6539 u98 98),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7539 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4170 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4178 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1139,(R (R (R Z6544 u44 44) u98 98) u108 108),Z1139,Z1139⟩,⟨Z2181,(R (R Z7547 u44 44) u108 108),Z2181,Z2181⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4504,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z6829 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,Z7812,Z2433,Z2433⟩,(R u128 Z3295 128)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z5098 u22 22) u56 56) u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1559 27),(R (R Z7009 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u36 Z2657 36),Z3545⟩,⟨⟨(R u65 Z859 65),Z5998,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1896 101),(R Z7238 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2841,Z3824⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4240 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z6606,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2296 37),(R (R Z7715 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u72 Z392 72),Z4604,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1404 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u128 (R u80 Z2481 80) 128),(R u128 Z3314 128)⟩,⟨⟨Z628,(R Z5171 u78 78),Z628,Z628⟩,⟨(R u24 Z1608 24),Z7057,(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R Z2696 u100 100),Z3602⟩,⟨⟨Z921,Z6066,Z921,Z921⟩,⟨(R u37 Z1960 37),(R (R Z7275 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u128 Z2899 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6645 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2348,Z2348⟩,(R Z3180 u64 64)⟩,⟨⟨Z471,(R Z4659 u56 56),Z471,Z471⟩,⟨Z1483,(R Z6907 u98 98),Z1483,Z1483⟩,Z2574,Z3375⟩,⟨⟨Z681,(R Z5413 u56 56),Z681,Z681⟩,⟨(R u36 Z1773 36),(R (R Z7121 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2748 u85 85),Z3668⟩,⟨⟨(R u27 Z947 27),(R (R Z6142 u44 44) u108 108),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1999 101),Z7367,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2940 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4408 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z6756,Z1355,Z1355⟩,⟨Z2388,(R (R Z7778 u44 44) u108 108),Z2388,Z2388⟩,Z3209⟩,⟨⟨Z512,(R Z4716 u56 56),Z512,Z512⟩,⟨Z1516,Z6983,Z1516,Z1516⟩,Z2623,Z3441⟩,⟨⟨(R u80 Z754 80),(R Z5528 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u36 Z1831 36),Z7150,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2800,Z3760⟩,⟨⟨Z1019,Z6367,Z1019,Z1019⟩,⟨Z2112,(R Z7512 u98 98),Z2112,Z2112⟩,(R u121 Z2973 121),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4186 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6570,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2214,Z7558,Z2214,Z2214⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R Z298 u78 78),Z4526,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1390 91),(R Z6840 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7820 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5115 u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1572 27),Z7014,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u36 Z2667 36),Z3564⟩,⟨⟨Z892,(R (R Z6002 u44 44) u108 108),Z892,Z892⟩,⟨(R u101 Z1901 101),(R Z7248 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2855,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4272,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),(R (R Z6629 u44 44) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2311 101),(R Z7733 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨(R u91 Z1424 91),(R (R Z6867 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2537,Z3318⟩,⟨⟨(R Z643 u5 5),(R (R Z5218 u22 22) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z7061 u44 44) u108 108),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2700,Z3615⟩,⟨⟨Z927,(R (R Z6075 u44 44) u108 108),Z927,Z927⟩,⟨(R u37 Z1970 37),(R (R Z7313 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2923 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4355 u22 22) u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,Z6690,Z1324,Z1324⟩,⟨Z2367,(R Z7755 u98 98),Z2367,Z2367⟩,(R u128 Z3186 128)⟩,⟨⟨Z480,Z4670,Z480,Z480⟩,⟨Z1496,(R Z6922 u98 98),Z1496,Z1496⟩,Z2585,Z3382⟩,⟨⟨Z691,(R Z5431 u22 22),Z691,Z691⟩,⟨(R Z1812 u100 100),(R Z7131 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3694⟩,⟨⟨(R u91 Z979 91),Z6158,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z2016 36),Z7374,(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u121 Z2944 121),Z4100⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1363 27),(R Z6769 u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2398,Z7784,Z2398,Z2398⟩,(R u128 Z3240 128)⟩,⟨⟨(R u27 Z531 27),(R Z5064 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1527,(R Z6992 u98 98),Z1527,Z1527⟩,Z2632,Z3456⟩,⟨⟨Z776,(R Z5798 u56 56),Z776,Z776⟩,⟨(R u37 Z1880 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2804,Z3776⟩,⟨⟨Z1031,Z6377,Z1031,Z1031⟩,⟨Z2135,(R (R (R Z7524 u44 44) u98 98) u108 108),Z2135,Z2135⟩,(R u121 Z2977 121),(R Z4154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4206,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z6576 u44 44) u108 108),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2221 u108 108),(R Z7693 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3093⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4540 u56 56),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R (R Z6849 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u128 Z2464 128),(R (R Z7825 u44 44) u108 108),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u80 Z602 80),(R Z5125 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1590 91),(R (R Z7019 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2680,Z3572⟩,⟨⟨(R Z908 u22 22),Z6016,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1933 101),(R Z7255 u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2886,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4304,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R Z6635 u44 44) u108 108),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2320 101),(R Z7737 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),Z6893,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2553,Z3337⟩,⟨⟨(R Z668 u78 78),Z5334,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7085 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 (R u21 Z2710 21) 37),Z3620⟩,⟨⟨Z931,Z6086,Z931,Z931⟩,⟨(R u37 Z1974 37),Z7347,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2931 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4366 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,Z6723,Z1344,Z1344⟩,⟨(R Z2378 u78 78),(R (R Z7769 u44 44) u108 108),(R Z2378 u78 78),(R Z2378 u78 78)⟩,(R u128 Z3195 128)⟩,⟨⟨Z489,Z4684,Z489,Z489⟩,⟨Z1501,Z6926,Z1501,Z1501⟩,(R Z2591 u98 98),Z3388⟩,⟨⟨Z735,(R (R Z5450 u22 22) u56 56),Z735,Z735⟩,⟨Z1817,(R (R Z7138 u44 44) u108 108),Z1817,Z1817⟩,Z2790,Z3716⟩,⟨⟨(R u24 Z990 24),(R (R Z6207 u44 44) u108 108),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u72 Z2057 72),(R (R Z7379 u44 44) u108 108),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 Z2948 57),(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4456 u56 56),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z1377 27),Z6774,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2412,Z7794,Z2412,Z2412⟩,Z3251⟩,⟨⟨(R u91 Z550 91),(R Z5072 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1539,(R Z6997 u98 98),Z1539,Z1539⟩,Z2642,Z3491⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5954,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7177,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2827 u56 56),Z3810⟩,⟨⟨(R Z1038 u88 88),(R Z6534 u98 98),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2150,(R (R Z7532 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2981 121),(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1162 21),(R (R Z6601 u44 44) u108 108),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2285 37),(R (R Z7705 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4592,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1400 27),Z6854,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7833,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z615 u108 108),(R (R Z5144 u56 56) u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1597 91),Z7032,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2688,Z3579⟩,⟨⟨Z913,Z6046,Z913,Z913⟩,⟨(R u101 Z1941 101),(R (R Z7265 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2891,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4328 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6641 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,(R Z7743 u98 98),Z2332,Z2332⟩,Z3158⟩,⟨⟨(R u65 Z450 65),Z4644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1455 21),Z6898,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2560,Z3352⟩,⟨⟨Z677,(R Z5359 u56 56),Z677,Z677⟩,⟨(R u36 Z1726 36),Z7089,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u101 Z2732 101),Z3642⟩,⟨⟨Z935,(R Z6130 u98 98),Z935,Z935⟩,⟨(R u101 Z1995 101),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2935 121),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4380,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1350,Z6737,Z1350,Z1350⟩,⟨Z2382,Z7773,Z2382,Z2382⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z508 u78 78),Z4700,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,Z6950,Z1507,Z1507⟩,Z2600,Z3432⟩,⟨⟨(R Z749 u16 16),(R (R Z5495 u22 22) u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u36 Z1824 36),(R (R Z7145 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2796,Z3754⟩,⟨⟨Z1005,(R (R Z6267 u44 44) u108 108),Z1005,Z1005⟩,⟨(R u121 Z2096 121),Z7386,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57),(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4472,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1381 91),Z6798,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R (R Z7800 u44 44) u108 108),Z2429,Z2429⟩,(R u128 Z3291 128)⟩,⟨⟨(R u91 Z558 91),(R (R Z5089 u22 22) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1550 u78 78),Z7003,(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2649,Z3519⟩,⟨⟨Z830,Z5993,Z830,Z830⟩,⟨(R u101 Z1892 101),Z7182,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2834,Z3817⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z6540 u98 98),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7542,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4180 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1140,(R Z6549 u98 98),Z1140,Z1140⟩,⟨(R Z2193 u44 44),(R (R Z7548 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4508,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R (R Z6832 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,Z7813,Z2434,Z2434⟩,(R u128 Z3297 128)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5100 u22 22) u78 78),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1560 27),Z7010,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u36 Z2661 36),Z3546⟩,⟨⟨(R u65 Z866 65),Z5999,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1897 101),(R (R Z7241 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2850,Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6610,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R Z7716 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4608 u56 56),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1421 91),(R (R Z6864 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),(R u128 Z3315 128)⟩,⟨⟨(R Z639 u5 5),(R Z5177 u78 78),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7058 u98 98),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2697 u100 100),Z3603⟩,⟨⟨Z922,Z6070,Z922,Z922⟩,⟨(R u37 Z1961 37),(R (R Z7276 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z2902 128),Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4342 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6646 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3181 u64 64)⟩,⟨⟨Z472,(R Z4660 u56 56),Z472,Z472⟩,⟨Z1489,(R (R Z6910 u44 44) u108 108),Z1489,Z1489⟩,Z2578,Z3376⟩,⟨⟨Z688,(R Z5422 u22 22),Z688,Z688⟩,⟨(R u36 Z1774 36),(R Z7128 u98 98),(R u36 Z1774 36),(R u36 Z1774 36)⟩,Z2753,Z3670⟩,⟨⟨(R u27 Z954 27),(R (R Z6143 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2000 101),Z7368,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2941 121),Z4088⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4412,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,(R (R Z6757 u44 44) u108 108),Z1356,Z1356⟩,⟨Z2389,(R (R Z7779 u44 44) u108 108),Z2389,Z2389⟩,Z3211⟩,⟨⟨(R u27 Z518 27),Z4724,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1519,(R (R Z6985 u44 44) u108 108),Z1519,Z1519⟩,Z2626,Z3443⟩,⟨⟨(R u80 Z757 80),(R Z5555 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u36 Z1834 36),(R (R Z7152 u44 44) u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2801,Z3762⟩,⟨⟨Z1025,Z6370,Z1025,Z1025⟩,⟨Z2117,(R (R Z7515 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2974 121),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4194 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z6573 u44 44) u108 108),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z7564,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z300,Z4528,Z300,Z300⟩,⟨(R u91 Z1391 91),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7821 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R u128 Z3301 128)⟩,⟨⟨(R u80 Z592 80),(R Z5116 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1580 91),(R (R Z7016 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2674,Z3566⟩,⟨⟨Z898,(R (R Z6003 u44 44) u108 108),Z898,Z898⟩,⟨(R u101 Z1902 101),(R Z7249 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2856,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1206 24),(R (R Z6631 u44 44) u108 108),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2313 101),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4620,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),Z6874,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3321⟩,⟨⟨(R Z644 u5 5),(R Z5231 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z7064,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u37 Z2703 37),Z3616⟩,⟨⟨Z928,(R (R Z6076 u44 44) u108 108),Z928,Z928⟩,⟨(R u37 Z1971 37),Z7317,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2924 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4358 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1329,Z6694,Z1329,Z1329⟩,⟨Z2372,(R Z7759 u98 98),Z2372,Z2372⟩,(R u128 Z3187 128)⟩,⟨⟨Z481,Z4672,Z481,Z481⟩,⟨(R Z1498 u85 85),Z6923,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2588 u98 98),Z3384⟩,⟨⟨(R Z694 u16 16),(R Z5432 u22 22),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1813 u100 100),(R Z7132 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2778 u22 22) u38 38),Z3696⟩,⟨⟨(R u91 Z980 91),Z6162,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7375,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2945 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1365 27),Z6770,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2401,Z7785,Z2401,Z2401⟩,(R u128 Z3245 128)⟩,⟨⟨(R u91 Z541 91),(R Z5065 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1531,(R Z6993 u98 98),Z1531,Z1531⟩,Z2636,Z3465⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5819 u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1882 37),(R (R Z7156 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2805,Z3784⟩,⟨⟨Z1035,Z6394,Z1035,Z1035⟩,⟨(R Z2138 u44 44),(R Z7528 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2978 121),(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6586,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2222,(R Z7695 u98 98),Z2222,Z2222⟩,(R u128 Z3096 128)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4544,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z6850,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u80 Z2465 80),(R (R Z7827 u44 44) u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u80 Z603 80),(R Z5127 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1591 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2682,Z3575⟩,⟨⟨(R Z909 u22 22),Z6018,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1934 101),(R (R Z7258 u44 44) u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u128 Z2887 128),Z3859⟩⟩,⟨⟨⟨Z35,(R Z4314 u22 22),Z35,Z35⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z6636 u44 44) u108 108),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2322 101),(R Z7739 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z441 65),Z4632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1430 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2554,Z3339⟩,⟨⟨(R Z669 u78 78),Z5335,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7086,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3633⟩,⟨⟨Z932,Z6087,Z932,Z932⟩,⟨(R u101 Z1985 101),Z7351,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2932 121),(R Z4050 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4368 u22 22),Z88,Z88⟩,⟨Z1345,(R (R Z6724 u44 44) u108 108),Z1345,Z1345⟩,⟨(R Z2379 u78 78),Z7770,(R Z2379 u78 78),(R Z2379 u78 78)⟩,(R u128 Z3196 128)⟩,⟨⟨Z501,Z4688,Z501,Z501⟩,⟨Z1503,Z6928,Z1503,Z1503⟩,(R Z2592 u98 98),Z3390⟩,⟨⟨Z738,(R (R Z5460 u22 22) u56 56),Z738,Z738⟩,⟨(R u36 Z1819 36),Z7139,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2791,Z3743⟩,⟨⟨(R u24 Z1000 24),Z6257,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2058 u100 100),(R (R Z7380 u44 44) u108 108),(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 Z2949 57),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4460,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1378 91),Z6775,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2420,(R (R Z7797 u44 44) u108 108),Z2420,Z2420⟩,Z3252⟩,⟨⟨(R u91 Z554 91),(R Z5079 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1544,(R Z6999 u98 98),Z1544,Z1544⟩,Z2644,Z3495⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5958,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1889 101),(R Z7178 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2828 u56 56),Z3811⟩,⟨⟨(R Z1040 u88 88),(R Z6537 u98 98),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2162,Z7536,Z2162,Z2162⟩,(R u121 Z2982 121),(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4226,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1164 21),(R (R Z6602 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2287 37),(R (R Z7712 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4594,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1401 27),(R (R Z6856 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u128 Z2475 128),Z7838,(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3311 128)⟩,⟨⟨Z618,(R Z5146 u78 78),Z618,Z618⟩,⟨(R u91 Z1598 91),Z7042,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2691,Z3589⟩,⟨⟨Z916,(R Z6061 u98 98),Z916,Z916⟩,⟨(R Z1957 u98 98),(R (R Z7272 u44 44) u108 108),(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u128 Z2893 128),Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4334 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6642 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R Z7744 u98 98),Z2341,Z2341⟩,Z3167⟩,⟨⟨Z455,Z4648,Z455,Z455⟩,⟨(R u21 Z1461 21),Z6899,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2565,Z3353⟩,⟨⟨Z678,(R Z5369 u56 56),Z678,Z678⟩,⟨(R Z1737 u38 38),Z7092,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2734 101),Z3661⟩,⟨⟨Z936,Z6134,Z936,Z936⟩,⟨(R u101 Z1996 101),(R Z7360 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2937 121),Z4066⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4390,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,(R Z6738 u98 98),Z1352,Z1352⟩,⟨Z2383,Z7774,Z2383,Z2383⟩,(R u128 Z3200 128)⟩,⟨⟨Z509,Z4704,Z509,Z509⟩,⟨Z1510,Z6951,Z1510,Z1510⟩,Z2616,Z3434⟩,⟨⟨(R u80 Z751 80),(R Z5500 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u36 Z1825 36),Z7146,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2797,Z3756⟩,⟨⟨(R u24 Z1008 24),(R (R Z6268 u44 44) u108 108),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u121 Z2102 121),Z7392,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57),(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4480,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1382 91),(R (R Z6799 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R (R Z7801 u44 44) u108 108),Z2430,Z2430⟩,(R u128 Z3292 128)⟩,⟨⟨Z560,(R (R Z5090 u22 22) u78 78),Z560,Z560⟩,⟨(R Z1552 u78 78),Z7004,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u36 Z2650 36),Z3521⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5994,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1893 101),(R Z7205 u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2837,Z3818⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z6541 u44 44) u98 98) u108 108),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2168 u98 98),Z7543,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4174 u56 56) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22470 ok22470)
